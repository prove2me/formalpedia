-- Prove2me | Theorems.hex_07.hex_a9.Thm_HKOT23_GKKT_concentration_trace_moment_ae
-- name    : HKOT23.GKKT.concentration_trace_moment_ae
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:17.285719+00:00
-- url     : https://prove2.me/theorems/07a92257-f753-507a-aac9-d10f868b8c9e
-- title:
--   Even trace moments from an almost surely bounded operator concentration tail
-- statement:
--   Let $(\Omega,\mu)$ be a probability space, let $d\ge1$, and let $A(\omega)\in\mathbb C^{d\times d}$ be Hermitian for every $\omega$. Assume $\|A(\cdot)\|$ and $\operatorname{Re}\operatorname{tr}(A(\cdot)^{2p})$ are measurable, and $\|A(\omega)\|\le B$ almost everywhere for some real $B$. Let $n\ge1$, $p\in\mathbb N$ with $p\le n$, and $a\ge320n$. If
--   $$\mu\{\|A\|>r\}\le81^n e^{-a\min(r^2,r)}\quad(r\ge0),$$
--   then
--   $$0\le\int\operatorname{Re}\operatorname{tr}(A^{2p})\,d\mu\le2d\left(\frac{320n}{a}\right)^p.$$
--
--   This is the matrix trace-moment consequence of the scalar tail-to-moment estimate.
-- source:
--   Local Lean source: `Solutions/HKOT23AEMomentBounds.lean`, lines 40–75 (module `Solutions.HKOT23AEMomentBounds`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Mathlib
import Theorems.hex_53.hex_25.Thm_HKOT23_GKKT_bernstein_dimension_moment_ae
import Theorems.hex_52.hex_f4.Thm_HKOT23_TraceMoments_even_trace_bounds
set_option autoImplicit false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.concentration_trace_moment_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} (hd : 0 < d)
    (A : Ω → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ x, (A x).IsHermitian)
    (hRm : Measurable (fun x => ‖A x‖))
    (B : ℝ) (hB : ∀ᵐ x ∂μ, ‖A x‖ ≤ B) (n p : ℕ) (hn : 0 < n) (hp : p ≤ n)
    (hTm : Measurable (fun x => (Matrix.trace ((A x)^(2*p))).re))
    (a : ℝ) (ha : 320*(n:ℝ) ≤ a)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {x | r < ‖A x‖} ≤
      (81:ℝ)^n*Real.exp (-a*min (r^2) r)) :
    0 ≤ (∫ x, (Matrix.trace ((A x)^(2*p))).re ∂μ) ∧
      (∫ x, (Matrix.trace ((A x)^(2*p))).re ∂μ) ≤
        2*(d:ℝ)*(320*(n:ℝ)/a)^p := by sorry
