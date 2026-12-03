-- Prove2me | Theorems.hex_24.hex_02.Thm_HKOT23_GKKT_scalar_bernstein_two_sided
-- name    : HKOT23.GKKT.scalar_bernstein_two_sided
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:07:43.603197+00:00
-- url     : https://prove2.me/theorems/24020f80-ea81-5321-bcf6-66ccc6aff063
-- title:
--   A two-sided scalar Bernstein inequality with explicit constants
-- statement:
--   Let $\mu$ be a probability measure and $Y$ a measurable real function with $\int Y\,d\mu=0$. Suppose, for every integer $p\ge2$,
--   $$\int|Y|^p\,d\mu\le27\,6^{p-2}p!,$$
--   and suppose $e^{|tY|}$ is integrable for every $t\in\mathbb R$. For $n\ge1$ independent samples $X_1,\ldots,X_n$ with law $\mu$ and every $r>0$,
--   $$\mathbb P\left\{\left|\sum_{i=1}^{n}Y(X_i)\right|\ge r\right\}\le2\exp\left(-\frac{r^2}{108n+12r}\right).$$
--
--   This supplies the explicit two-sided concentration estimate for centered scalar measurement observables.
-- source:
--   Local proved source: [Solutions/HKOT23ScalarBernstein.lean, lines 8–39](/home/krivi/internship/lean/Solutions/HKOT23ScalarBernstein.lean:8) (source module Solutions.HKOT23ScalarBernstein). GKKT20 Theorem 6, two-sided scalar Bernstein argument with the explicit constants used in this local formalization; Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
import Theorems.hex_20.hex_91.Thm_HKOT23_GKKT_scalar_bernstein_upper_tail
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.scalar_bernstein_two_sided {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hY : Measurable Y)
    (hmean : (∫ ω, Y ω ∂μ)=0)
    (hm : ∀ p : ℕ, 2 ≤ p → (∫ ω, |Y ω|^p ∂μ) ≤
      27*(6:ℝ)^(p-2)*(p.factorial:ℝ))
    (hExp : ∀ t : ℝ, Integrable (fun ω => Real.exp |t*Y ω|) μ)
    (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r) :
    (Measure.pi (fun _ : Fin n => μ)).real {x | r ≤ |∑ i, Y (x i)|} ≤
      2*Real.exp (-r^2/(108*(n:ℝ)+12*r)) := by sorry
