-- Prove2me | Theorems.hex_22.hex_25.Thm_APSCounting893_Main_finite_field_scalar_under_root_embedding
-- name    : APSCounting893.Main.finite_field_scalar_under_root_embedding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:46:08.662544+00:00
-- url     : https://prove2.me/theorems/22256e7e-9127-5214-aa3f-9ea6dd250eed
-- title:
--   Finite-field power-basis coefficients under an actual root embedding
-- statement:
--   Let p be a prime, let $f\in\mathbb F_p[T]$ be irreducible, and present the coefficient field as $E=\mathbb F_p[T]/(f)$. Let K be a field equipped with a homomorphism $\sigma:\mathbb F_p\to K$, and let $\beta\in K$ satisfy $f^\sigma(\beta)=0$. There exists an injective field homomorphism $\phi:E\to K$ sending the distinguished generator to beta. For every valid power-basis coefficient vector $(c_0,\ldots,c_{r-1})$ in the input representation,
--   $$
--   \phi\!\left(\sum_{i=0}^{r-1}\overline{c_i}\alpha^i\right)
--   =\sum_{i=0}^{r-1}c_i\beta^i.
--   $$
--   The encoded coordinates have denominator one and canonical residues between zero and p minus one; the numerator is interpreted in K by the integer cast.
--
--   This verifies the coefficient semantics used when lifting finite-field circuit constants to a polynomial in a root parameter. The homomorphism and coefficient identity concern the actual presented field, with no characteristic bound or change to its encoding.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, arithmetic in presented finite fields. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Andrews–Garg–Schost, arXiv:2602.17904, Theorem 6.7, finite extension case, printed p. 50 (PDF page 52): represent the field as F_p[z]/(g), lift coefficients to Z[z], and use the natural quotient homomorphism. https://arxiv.org/pdf/2602.17904. This is the power-basis/root-embedding coefficient identity underlying that lifting.

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.finite_field_scalar_under_root_embedding
    (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)) (hf : Irreducible f)
    (K : Type) [Field K] (σ : ZMod p →+* K)
    (β : K) (hβ : f.eval₂ σ β=0) :
    ∃ φ : (CoefficientPresentation.finite p hp f hf).Field →+* K,
      Function.Injective φ ∧
      φ (CoefficientPresentation.finite p hp f hf).generator=β ∧
      ∀ cs : List ℚ,(CoefficientPresentation.finite p hp f hf).ValidScalar cs →
        φ ((CoefficientPresentation.finite p hp f hf).scalar cs)=
          ∑ i ∈ Finset.range cs.length,(cs[i]!.num : K)*β^i := by sorry
