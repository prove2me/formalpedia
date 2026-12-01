-- Prove2me | Theorems.hex_07.hex_cd.Thm_APSCounting893_Main_field_normalization_bad_polynomial
-- name    : APSCounting893.Main.field_normalization_bad_polynomial
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:19:06.605988+00:00
-- url     : https://prove2.me/theorems/07cd5558-4e16-55e5-89f3-81ef441aaacf
-- title:
--   Finite-grid failure bound for prescribed normalization in arbitrary characteristic
-- statement:
--   Let $K$ be algebraically closed in arbitrary characteristic and let $F:K^n\to K^{n+1}$ have coordinate degrees at most $d\ge2$, with $n\ge1$ and image closure $Y$ of dimension $n$. There is a nonzero polynomial $q\in K[c_1,\ldots,c_n]$ of degree at most $d^n$ such that every $c$ with $q(c)\ne0$ gives a finite surjective Noether normalization $\pi_c(y)_i=y_i-c_i y_{n+1}$ of $Y$, with injective coordinate pullback and integral coordinates. For every nonempty finite $B\subset K$, independent uniform choices $c_i\in B$ satisfy
--   $$
--   \Pr[\pi_c\text{ fails to give this normalization}]
--   \le\frac{d^n}{|B|}.
--   $$
--   The bad polynomial is the highest homogeneous part of the actual image hypersurface equation evaluated at $(c,1)$. This is the quantitative normalization ingredient of Remark 3.16, including arbitrary characteristic.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 3.15 and Remark 3.16, printed p. 15, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The source uses the highest homogeneous part P_delta(c,1) and Schwartz–Zippel; the image degree bound gives delta <= d^n.

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main MvPolynomial Classical

theorem APSCounting893.Main.field_normalization_bad_polynomial
    (K : Type) [Field K] [IsAlgClosed K] (F : FieldGeometry.ReducedMap K) :
    ∃ q : Polynomials K F.n, q ≠ 0 ∧ q.totalDegree ≤ F.d ^ F.n ∧
      (∀ c, eval c q ≠ 0 → FieldGeometry.IsNormalization (imageClosure F.F) c) ∧
      (∀ B : Finset K, B.Nonempty →
        ((Fintype.piFinset fun _ : Fin F.n => B).filter
          (fun c => ¬ FieldGeometry.IsNormalization (imageClosure F.F) c)).card /
            ((B.card : ℚ≥0) ^ F.n) ≤ (F.d ^ F.n : ℚ≥0) / B.card) := by sorry
