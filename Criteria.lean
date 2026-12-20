import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
Proposed variant for MathOverflow 293816, https://mathoverflow.net/questions/293816.
Iliya Ravesh with OpenAI Codex. No catalogue ID has been assigned.
The two clauses distinguish bounds independent of all targets from bounds for
a prescribed family of p-adic targets. The derivative acts on X_i G_i.
All polynomials are given by integer expressions. Targets are represented by
compatible integer tuples at each precision. An upper bound is encoded by
labels separating distinct residue classes, with the label budget uniform.
-/
namespace CongruenceCriteria
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℤ

/-- Expressions for integral polynomials. -/
inductive Poly (n : ℕ) where
  | num : ℤ → Poly n
  | var : Fin n → Poly n
  | add : Poly n → Poly n → Poly n
  | mul : Poly n → Poly n → Poly n

def val (x : Vec n) : Poly n → ℤ
  | .num c => c
  | .var i => x i
  | .add f g => val x f + val x g
  | .mul f g => val x f * val x g

def deriv (x v : Vec n) : Poly n → ℤ
  | .num _ => 0
  | .var i => v i
  | .add f g => deriv x v f + deriv x v g
  | .mul f g => val x f * deriv x v g + deriv x v f * val x g

def shift (x v : Vec n) (a : ℤ) : Vec n := fun i => x i + a * v i

abbrev System (n : ℕ) := Fin n → Poly n
def torus (p : ℕ) (x : Vec n) : Prop := ∀ i, ¬ (p : ℤ) ∣ x i
def close (p k : ℕ) (x y : Vec n) : Prop := ∀ i, (p : ℤ)^k ∣ y i - x i
def sol (F : System n) (p k : ℕ) (u x : Vec n) : Prop :=
  torus p x ∧ ∀ i, (p : ℤ)^k ∣ val x (F i) - u i

/-- At most C residue classes: distinct classes must have distinct labels. -/
def atMost (F : System n) (p k C : ℕ) (u : Vec n) : Prop :=
  ∃ label : Vec n → Fin C, ∀ x y, sol F p k u x → sol F p k u y →
    label x = label y → close p k x y

def bound (F : System n) (p k C : ℕ) : Prop := ∀ u, atMost F p k C u

/-- The derivative has no primitive kernel vector modulo p^(s+1). -/
def regular (F : System n) (p s : ℕ) : Prop :=
  ∀ x v : Vec n, torus p x → (∀ i, (p : ℤ)^(s+1) ∣ deriv x v (F i)) →
    ∀ i, (p : ℤ) ∣ v i

def test (F : System n) (p s : ℕ) (u : Vec n) : Prop :=
  ∀ x v : Vec n, sol F p ((s+1)+(s+1)) u x →
    (∀ i, (p : ℤ)^(s+1) ∣ deriv x v (F i)) → ∀ i, (p : ℤ) ∣ v i

/-- Clearing the inverse on the unit torus gives F_j = X_j G_j. -/
def system (G : System n) : System n := fun i => .mul (.var i) (G i)

def UniformBound (G : System n) : Prop :=
  ∃ C : ℕ, ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k → bound (system G) p k C

/-- Integer representatives U p k of a prescribed p-adic tuple, one for each prime.
No compatibility across different primes is required. -/
def Compatible (U : ℕ → ℕ → Vec n) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ l k : ℕ, 0 < l → l ≤ k → close p l (U p k) (U p l)

def PrescribedBound (G : System n) (U : ℕ → ℕ → Vec n) : Prop :=
  ∃ C : ℕ, ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k → atMost (system G) p k C (U p k)

def target : Prop :=
  ∀ (n : ℕ) (G : System n),
    (UniformBound G ↔
      (∃ B : ℕ, ∀ p : ℕ, p.Prime → bound (system G) p 1 B) ∧
      (∃ C : ℕ, ∀ p : ℕ, p.Prime → ∃ s : ℕ, p^s ≤ C ∧ regular (system G) p s)) ∧
    (∀ U : ℕ → ℕ → Vec n, Compatible U →
      (PrescribedBound G U ↔
      (∃ B : ℕ, ∀ p : ℕ, p.Prime → atMost (system G) p 1 B (U p 1)) ∧
      (∃ C : ℕ, ∀ p : ℕ, p.Prime → ∃ s : ℕ, p^s ≤ C ∧
        test (system G) p s (U p ((s+1)+(s+1))))))

end CongruenceCriteria
