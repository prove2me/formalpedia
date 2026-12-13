-- Prove2me | Theorems.hex_3f.hex_4a.Thm_VSPSqrt_theorem_6_4
-- name    : VSPSqrt.theorem_6_4
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:42:26.119567+00:00
-- url     : https://prove2.me/theorems/3f4a3450-0981-59bc-9fe4-3a74da614cbf
-- title:
--   Theorem 6.4 — split moment bound
-- statement:
--   For every real tensor $A$ of order $r\ge1$, independent standard Gaussian vectors $G_1,\dots,G_r$, and every $q\ge2$,
--   $$\|A(G_1,\dots,G_r)\|_q\le4^r\Bigl(q^{\lfloor r/2\rfloor/2}\|A\|_{\rm HS}+r^{(r-1)/2}\max_{Q\in\mathcal P(r)}q^{|Q|/2}\|A\|_Q\Bigr).$$
--
--   The Hilbert–Schmidt term costs only $q^{\lfloor r/2\rfloor/2}$, instead of the hypercontractive $q^{r/2}$. This saving is what Section 7 needs.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 6, Theorem 6.4, p. 19

import Mathlib
import Definitions.hex_5e.hex_ee.Def_VSPSqrt_Tensor

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem theorem_6_4 {r : ℕ} (hr : 1 ≤ r) {N : Fin r → ℕ} (A : Tensor ℝ r N) (q : ℝ)
    (hq : 2 ≤ q) :
    eLpNorm (evalT A) (ENNReal.ofReal q) (slotLaw N) ≤
      ENNReal.ofReal (4 ^ r * (q ^ (((r / 2 : ℕ) : ℝ) / 2) * hsNorm A +
        (r : ℝ) ^ (((r : ℝ) - 1) / 2) * maxPartTerm A q)) := by sorry
end VSPSqrt
