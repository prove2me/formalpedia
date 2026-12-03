-- Prove2me | Theorems.hex_20.hex_91.Thm_HKOT23_GKKT_scalar_bernstein_upper_tail
-- name    : HKOT23.GKKT.scalar_bernstein_upper_tail
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:05:40.757496+00:00
-- url     : https://prove2.me/theorems/20914af0-e9b3-5ffd-9f26-893b3dfe3458
-- title:
--   Upper Bernstein tail under the scalar moment condition
-- statement:
--   Let $(\Omega,\mu)$ be a probability space and let $Y:\Omega\to\mathbb R$ be measurable with mean zero. Assume $\int|Y|^p\,d\mu\le27\,6^{p-2}p!$ for every integer $p\ge2$, and assume $e^{|tY|}$ is integrable for every real $t$. For $n\ge1$ independent samples and $r>0$,
--   $$\mu^{\otimes n}\left\{x:\sum_{i=0}^{n-1}Y(x_i)\ge r\right\}\le\exp\left(-\frac{r^2}{108n+12r}\right).$$
--
--   This is the scalar upper-tail estimate applied to the quadratic-form tests of the tomography estimator.
-- source:
--   Local Lean source: `Solutions/HKOT23ScalarChernoff.lean`, lines 42–79 (module `Solutions.HKOT23ScalarChernoff`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Mathlib
import Theorems.hex_56.hex_64.Thm_HKOT23_GKKT_independent_sum_chernoff
import Theorems.hex_68.hex_dd.Thm_HKOT23_GKKT_scalar_bernstein_mgf
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.scalar_bernstein_upper_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y)
    (hmean : (∫ ω, Y ω ∂μ)=0)
    (hm : ∀ p : ℕ, 2 ≤ p → (∫ ω, |Y ω|^p ∂μ) ≤
      27*(6:ℝ)^(p-2)*(p.factorial:ℝ))
    (hExp : ∀ t : ℝ, Integrable (fun ω => Real.exp |t*Y ω|) μ)
    (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r) :
    (Measure.pi (fun _ : Fin n => μ)).real {x | r ≤ ∑ i, Y (x i)} ≤
      Real.exp (-r^2/(108*(n:ℝ)+12*r)) := by sorry
