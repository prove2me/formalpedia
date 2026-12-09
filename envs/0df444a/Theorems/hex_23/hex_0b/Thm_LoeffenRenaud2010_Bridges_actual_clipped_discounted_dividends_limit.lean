-- Prove2me | Theorems.hex_23.hex_0b.Thm_LoeffenRenaud2010_Bridges_actual_clipped_discounted_dividends_limit
-- name    : LoeffenRenaud2010.Bridges.actual_clipped_discounted_dividends_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:27:58.096481+00:00
-- url     : https://prove2.me/theorems/230b06a3-65a8-52ca-93e5-3efabbc4bd79
-- title:
--   Clipped stopped cash limits to the actual total discounted dividends
-- statement:
--   Use monotone convergence inside each Stieltjes measure and then over original outcomes.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_clipped_discounted_dividends_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hM : ∀ n : ℕ, AEMeasurable (fun ω =>
      ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (n : ℝ),
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D ω)) P) :
    Tendsto (fun n : ℕ => ∫⁻ ω,
      ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (n : ℝ),
        ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D ω) ∂P)
      atTop (𝓝 (dividendValue X q x D)) := by
  sorry
