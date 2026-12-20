# Jacobian criteria for uniform bounds on polynomial congruences

Iliya Ravesh · December 2026

This preprint answers [MathOverflow 293816](https://mathoverflow.net/questions/293816) with exact criteria for unit solutions of polynomial congruences. It treats a fixed prime and target, a fixed integral target across primes, and a bound uniform over every target.

- [Preprint (PDF)](paper/MO293816.pdf)
- [LaTeX source](Manuscript.tex)
- [Lean source](MO293816.lean)
- [Uniform bounds for all targets and for prescribed targets](Uniform.md) · [Complete Lean proofs of these two additional criteria](Uniform.lean)

## Reproduce the Lean checks

With [Elan](https://github.com/leanprover/elan), run from the repository root.

```sh
lake update
lake exe cache get
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true MO293816.lean
```

The project pins Lean 4.33.1 and Mathlib. The file checks the local matrix divisibility argument and the prime-power divisibility criterion for a square. The manuscript gives the complete mathematical proof. Run `pdflatex Manuscript.tex` twice to rebuild the PDF.

OpenAI Codex developed the argument and Lean lemmas and drafted the preprint.
