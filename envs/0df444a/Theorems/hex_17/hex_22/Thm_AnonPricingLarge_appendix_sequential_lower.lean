-- Prove2me | Theorems.hex_17.hex_22.Thm_AnonPricingLarge_appendix_sequential_lower
-- name    : AnonPricingLarge.appendix_sequential_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:46:19.676026+00:00
-- url     : https://prove2.me/theorems/1722ae90-59a6-5c1b-8fd1-1fbd45f69d47
-- title:
--   Sequential revenue of the two-group lower-bound instance
-- statement:
--   Fix $k\ge1$ and an integer $m\ge2$. In the Appendix A.1 instance, $m$ agents have law $\mathrm{Tri}_{1/m,1/m^2}$ and $m^{10}$ have law $\mathrm{Tri}_{1/(mk),1/m}$. Sequential posted prices achieve
--   $$\mathrm{SPP}_k\ge 2-\frac{2+2^{k+1}}m.$$
--   The explicit error tends to zero for every fixed supply.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Appendix A.1, pp. 21–22, two-group construction and the limiting revenue calculation.

import Definitions.hex_01.hex_75.Def_AnonPricingLarge_triLaw
import Definitions.hex_7d.hex_47.Def_AnonPricingLarge_SPP
open MeasureTheory AnonPricingLarge

theorem AnonPricingLarge.appendix_sequential_lower (k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m)
    (F : Fin (m + m^10) → ProbabilityMeasure ℝ)
    (hF : ∀ i, (F i : Measure ℝ) = if (i:ℕ) < m then triLaw (1/(m:ℝ)) (1/(m:ℝ)^2)
        else triLaw (1/((m:ℝ)*k)) (1/(m:ℝ))) :
    ENNReal.ofReal (2-(2+2*(2:ℝ)^k)/m) ≤ SPP k F := by sorry
