# Two finite-precision criteria for polynomial congruences

Iliya Ravesh · 20 December 2026
Proof development, Lean formalization and drafting with OpenAI Codex.

[Source question](https://mathoverflow.net/questions/293816) · [Lean file](Uniform.lean)

## Scope

Let $G_1,\ldots,G_n$ be integral polynomials in $n$ variables and put
$F_j=X_jG_j$. On unit tuples the equation $G_j(x)=u_j/x_j$ modulo $p^k$
is equivalent to $F_j(x)=u_j$ modulo $p^k$. Write $N(p,k,u)$ for the
number of unit solutions. A vector is primitive at $p$ if some coordinate
is nonzero modulo $p$. Write $J$ for the derivative of **F**, including the
factor $X_j$ in each component.

The question fixes targets but asks for a constant depending only on the
polynomials. These two readings have different quantifiers. The first
result below gives a bound independent of all targets. The second allows
one prescribed target per prime and the bound can depend on that family.

## The criteria

**Uniform over targets** (Lean `uniform_iff`). A single bound on $N(p,k,u)$
for all primes, positive exponents and targets exists if and only if both
conditions hold.

1. The numbers $N(p,1,u)$ are bounded by a common $B$.
2. There is a common $C$ such that for each prime one can choose an integer
   $s\ge0$ with $p^s\le C$ for which $J(x)v$ is nonzero modulo $p^{s+1}$
   for every unit tuple $x$ and every primitive $v$.

**Prescribed targets** (Lean `prescribed_iff`). Fix $u_p$ in each
$p$-adic integer space. The same equivalence holds with the first condition
restricted to $u_p$ and the second tested only at unit tuples solving
$F(x)=u_p$ modulo $p^{2s+2}$. The choice of $s$ may vary with $p$.
For primes larger than $C$ only $s=0$ is possible. The tests use finitely
many residues per prime, while the quantification over primes remains global.

## Proof

Suppose a common bound is $M$. The first condition is immediate. Choose
$s$ minimal with $q=p^{s+1}>M+1$, so $p^s\le M+1$. If the second test
fails, take a witnessing $x,v$. For the all-target case choose $u=F(x)$.
For the prescribed case $x$ already solves the prescribed equation modulo
$q^2$. By integral polynomial expansion,

$$F(x+qav)\equiv F(x)+qaJ(x)v\equiv F(x)\pmod{q^2}.$$

As $a$ runs from zero to $q-1$, a primitive coordinate gives $q$ distinct
unit solutions, contradicting the bound.

Conversely, fix $p,k,u$ and the corresponding $s$. Two solutions $x,y$
agreeing modulo $p^{s+1}$ agree modulo $p^{\max(k-s,0)}$. Indeed if they
agree modulo $p^t$ with $s+1\le t<k-s$, write $y=x+p^t v$. Since
$2t\ge t+s+1$ and $k\ge t+s+1$, expansion gives $J(x)v=0$ modulo
$p^{s+1}$. The test applies even with prescribed targets because
$k\ge 2s+2$. Thus $p$ divides every coordinate of $v$, proving the step.

Label solutions by their residue solution modulo $p$, the next $s$ base-$p$
digits in each coordinate, and $s$ digits starting at position
$\max(k-s,0)$ (positions start at zero). Equal labels imply agreement
modulo $p^k$ by the preceding paragraph, even when the digit ranges overlap.
The Lean construction uses at most $B(C+1)^{2n}$ labels.

## Formal conventions and checks

* `Poly` uses constants, variables, addition and multiplication. Negative
  coefficients are allowed. Every integral polynomial has such an expression.
  `expansion` proves the quadratic remainder identity by structural induction.
* `Compatible` is the inverse-limit description of each target. Every finite
  target lifts to an integer tuple, so quantifying over all integer targets
  at precision $k$ covers every possible residue target.
* `atMost` assigns one of a fixed number of labels to each representative,
  with equal labels on solutions implying equal residues. This bounds the
  class count by selecting one representative per class. Conversely, enumerate
  the classes and extend the labels arbitrarily off the solution set.
  A positive bound can always be used, including for empty fibers.
* For $G_1=1$ the derivative is one and each target has at most one solution.
  For $G_1=0$ the zero target has unbounded counts, whereas the prescribed
  target one gives empty fibers. The two versions therefore differ even in
  dimension one.

These are alternate criteria. The Lean file does not formalize the paper's
geometric monomial characterization, its exact eventual count, or the
equivalence between Lean polynomial libraries and this expression syntax.

Run with the repository's pinned Lean 4.33.1 and Mathlib after setup.

```sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Uniform.lean
```

Both axiom reports list only propositional extensionality, classical choice
and quotient soundness.

## Standalone statement for review

[Criteria.lean](Criteria.lean) defines the precise proposed target without
assuming either result. [VerifyCriteria.lean](VerifyCriteria.lean) imports
that file and proves both clauses together as `CongruenceCriteria.verified`.
These files are for review pending assignment of a catalogue ID.

```sh
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o Criteria.olean Criteria.lean
lake env bash -c 'LEAN_PATH=".:$LEAN_PATH" lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true VerifyCriteria.lean'
```
