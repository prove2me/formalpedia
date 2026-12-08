-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.left_reserve_nonnegative_before_original_ruin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:49:14.23488+00:00
-- url     : https://prove2.me/submissions/6ed9a877-44b0-4d7e-b28d-af9cd90c0ad2

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (w : Ω) (t : ℝ≥0) (v : ℝ)
    (ht : 0 < t)
    (hlim : Tendsto (fun u => riskProcess X x D u w) (𝓝[<] t) (𝓝 v))
    (hbefore : (t : ℝ≥0∞) ≤ ruinTime X x D w) : 0 ≤ v := by
  let _ : (𝓝[<] t : Filter ℝ≥0).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with u hu
  change u < t at hu
  by_contra! hneg
  have H : ruinTime X x D w ≤ (u : ℝ≥0∞) := by
    exact (iInf_le _ u).trans (iInf_le _ hneg)
  exact (not_lt_of_ge (hbefore.trans H)) (WithTop.coe_lt_coe.mpr hu)
