import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul

/-!
The formalized local divisibility argument for MathOverflow 293816.
The adjugate identity and the polynomial Taylor remainder supply the two
matrix hypotheses of `taylor_congruence_bound` over the p-adic integers.
-/

namespace MO293816
open Matrix

variable {R : Type*} [CommRing R] [IsDomain R]

private theorem cancel_exact_power {π d z : R} {s l : ℕ} (hπ : Prime π)
    (hd : π ^ s ∣ d) (hexact : ¬ π ^ (s + 1) ∣ d)
    (h : π ^ (s + l) ∣ d * z) : π ^ l ∣ z := by
  obtain ⟨b, rfl⟩ := hd
  have hb : ¬ π ∣ b := by
    intro hpb
    apply hexact
    rw [pow_succ]
    exact mul_dvd_mul_left _ hpb
  rw [pow_add, mul_assoc, mul_dvd_mul_iff_left (pow_ne_zero s hπ.ne_zero)] at h
  exact hπ.pow_dvd_of_dvd_mul_left l hb h

theorem taylor_congruence_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {π d : R} (hπ : Prime π) (A B : Matrix ι ι R)
    (hBA : B * A = d • (1 : Matrix ι ι R))
    {v : ι → R} {k s : ℕ}
    (hd : π ^ s ∣ d) (hexact : ¬ π ^ (s + 1) ∣ d)
    (hclose : ∀ i, π ^ (s + 1) ∣ v i)
    (htaylor : ∀ t : ℕ, (∀ i, π ^ t ∣ v i) → ∀ i, π ^ min k (2 * t) ∣ (A *ᵥ v) i) :
    ∀ i, π ^ (k - s) ∣ v i := by
  have hstep (t : ℕ) (hst : s < t) (ht : t + 1 ≤ k - s)
      (hv : ∀ i, π ^ t ∣ v i) (i : ι) : π ^ (t + 1) ∣ v i := by
    have hpow : π ^ (s + (t + 1)) ∣ π ^ min k (2 * t) :=
      pow_dvd_pow _ (Nat.le_min.mpr ⟨by omega, by omega⟩)
    have hmul : π ^ (s + (t + 1)) ∣ (B *ᵥ (A *ᵥ v)) i := by
      change _ ∣ ∑ j, B i j * (A *ᵥ v) j
      exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hpow.trans (htaylor t hv j)) _
    rw [mulVec_mulVec, hBA, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at hmul
    exact cancel_exact_power hπ hd hexact hmul
  have hall (t : ℕ) : t ≤ k - s → ∀ i, π ^ t ∣ v i := by
    induction t with
    | zero =>
      intro _ i
      simp
    | succ t ih =>
      intro ht i
      by_cases h : t + 1 ≤ s + 1
      · exact (pow_dvd_pow π h).trans (hclose i)
      · exact hstep t (by omega) ht (ih (by omega)) i
  exact hall (k - s) le_rfl

theorem square_dvd_iff {π z : R} (hπ : Prime π) (k : ℕ) :
    π ^ k ∣ z ^ 2 ↔ π ^ ((k + 1) / 2) ∣ z := by
  induction k using Nat.strong_induction_on generalizing z with
  | h k ih =>
    constructor
    · intro hk
      rcases k with _ | k
      · simp
      have hdiv : π ∣ z := hπ.dvd_of_dvd_pow (by
        have hpow := pow_dvd_pow π (show 1 ≤ k + 1 by omega)
        rw [pow_one] at hpow
        exact hpow.trans hk)
      rcases k with _ | k
      · simpa using hdiv
      obtain ⟨y, rfl⟩ := hdiv
      have hky : π ^ k ∣ y ^ 2 := by
        rw [mul_pow, show k + 1 + 1 = 2 + k by omega, pow_add,
          mul_dvd_mul_iff_left (pow_ne_zero 2 hπ.ne_zero)] at hk
        exact hk
      have hy := (ih k (by omega)).mp hky
      rw [show (k + 1 + 1 + 1) / 2 = (k + 1) / 2 + 1 by omega, pow_succ']
      exact mul_dvd_mul_left _ hy
    · intro hz
      have hh := pow_dvd_pow_of_dvd hz 2
      rw [← pow_mul] at hh
      exact (pow_dvd_pow π (show k ≤ ((k + 1) / 2) * 2 by omega)).trans hh

#print axioms taylor_congruence_bound
#print axioms square_dvd_iff

end MO293816
