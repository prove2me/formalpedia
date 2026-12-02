-- Prove2me | Theorems.hex_39.hex_06.Thm_HKOT23_GKKT_shifted_bernstein_exponential
-- name    : HKOT23.GKKT.shifted_bernstein_exponential
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:36:26.701659+00:00
-- url     : https://prove2.me/theorems/39066bcf-b0b8-5574-8187-971bae8d4d9c
-- title:
--   Exponential integrability of a shifted Bernstein tail variable
-- statement:
--   Let $(\Omega,\mu)$ be a probability space and let $R:\Omega\to[0,\infty)$ be measurable and bounded above everywhere by a real constant. Let $n\ge1$ and $a>0$, and assume
--   $$\mu\{R>r\}\le81^n e^{-a\min(r^2,r)}\quad(r\ge0).$$
--
--   Then
--   $$\int\exp\left(\frac{4\max\{0,a\min(R^2,R)-320n\}}{512}\right)\,d\mu\le2.$$
--
--   This shifted exponential bound is the intermediate estimate used to extract even moments despite the dimension prefactor.
-- source:
--   Local Lean source: `Solutions/HKOT23TailMoments.lean`, lines 103–163 (module `Solutions.HKOT23TailMoments`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Mathlib
import Theorems.hex_65.hex_1f.Thm_HKOT23_GKKT_exponential_moment_of_tail
set_option autoImplicit false
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open MeasureTheory Set

theorem HKOT23.GKKT.shifted_bernstein_exponential {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → ℝ) (hR : ∀ x, 0 ≤ R x) (hRm : Measurable R)
    (B : ℝ) (hB : ∀ x, R x ≤ B) (n : ℕ) (hn : 0 < n)
    (a : ℝ) (ha : 0 < a)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {x | r < R x} ≤
      (81:ℝ)^n*Real.exp (-a*min (r^2) r)) :
    (∫ x, Real.exp ((4*max 0 (a*min ((R x)^2) (R x)-320*(n:ℝ)))/512) ∂μ) ≤ 2 := by sorry
