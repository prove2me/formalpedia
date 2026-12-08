-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_no_dividend_ruin_late_for_large_reserve
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T09:23:28.94007+00:00
-- url     : https://prove2.me/submissions/dc8718fb-4a70-40d9-b711-3afc1a4f0e9e

import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon
import Theorems.hex_37.hex_97.Thm_LoeffenRenaud2010_Bridges_no_dividend_ruin_is_chapter_eight_lower_clock
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (w : Ω) (T : ℝ≥0) :
    ∀ᶠ x in (atTop : Filter ℝ),
      (T : ℝ≥0∞) ≤ ruinTime X x (fun _ _ => 0) w := by
  obtain ⟨L,hL⟩ := AvramDividend.Classical.levy_path_bddBelow_finite_horizon X T w
  filter_upwards [eventually_ge_atTop (max 0 (-L))] with x hx
  have hx0 : 0 ≤ x := (le_max_left _ _).trans hx
  have hxL : -L ≤ x := (le_max_right _ _).trans hx
  rw [LoeffenRenaud2010.Bridges.no_dividend_ruin_is_chapter_eight_lower_clock X x hx0 w]
  unfold Kyprianou.Ch08.tauMinus
  apply le_sInf
  rintro _ ⟨u,_,rfl,hu⟩
  apply WithTop.coe_le_coe.mpr
  by_contra! h
  have H := hL (show X.X u w ∈ {y : ℝ | ∃ s : ℝ≥0, s ≤ T ∧ y = X.X s w}
    from ⟨u,h.le,rfl⟩)
  linarith
