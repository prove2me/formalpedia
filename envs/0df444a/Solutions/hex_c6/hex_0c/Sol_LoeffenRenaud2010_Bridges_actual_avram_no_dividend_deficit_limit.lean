-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_no_dividend_deficit_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T09:54:28.948849+00:00
-- url     : https://prove2.me/submissions/320dbb76-1d30-4839-94b5-f93f5be33642

import Theorems.hex_f5.hex_71.Thm_LoeffenRenaud2010_Bridges_actual_avram_deficit_integrable_envelope
import Theorems.hex_1a.hex_2f.Thm_LoeffenRenaud2010_Bridges_actual_avram_no_dividend_terminal_geometry
import Theorems.hex_f6.hex_35.Thm_LoeffenRenaud2010_Bridges_actual_no_dividend_ruin_late_for_large_reserve
import Theorems.hex_60.hex_67.Thm_LoeffenRenaud2010_Bridges_discounted_deficit_vanishing_dct
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (hmean : LoeffenRenaud2010.finiteMean X.ν) :
    (∀ x ≥ (0 : ℝ), Integrable
      (LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0)) P) ∧
    Tendsto (fun x : ℝ => ∫ w,
      LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0) w ∂P) atTop (𝓝 0) := by
  obtain ⟨E,hE,hEnv⟩ :=
    LoeffenRenaud2010.Bridges.actual_avram_deficit_integrable_envelope X q hq hmean
  let F (x : ℝ) := LoeffenRenaud2010.discountedTerminal X q x 0 1 (fun _ _ => 0)
  have hG (x : ℝ) (hx : 0 ≤ x) :=
    LoeffenRenaud2010.Bridges.actual_avram_no_dividend_terminal_geometry X x q hx
  have hbound (x : ℝ) (hx : 0 ≤ x) : ∀ᵐ w ∂P, ‖F x w‖ ≤ E w := by
    filter_upwards [hEnv] with w hw
    exact (hw.2 x _ (hG x hx).1 ((hG x hx).2.2.1 w) ((hG x hx).2.2.2 w)).2
  refine ⟨fun x hx => hE.mono' (hG x hx).2.1.aestronglyMeasurable (hbound x hx),?_⟩
  apply LoeffenRenaud2010.Bridges.discounted_deficit_vanishing_dct P F E hE
    (fun x hx => (hG x hx).2.1.aestronglyMeasurable) hbound (q/2) (by linarith)
  filter_upwards [hEnv] with w hw
  intro T hT
  have hl := LoeffenRenaud2010.Bridges.actual_no_dividend_ruin_late_for_large_reserve X w T.toNNReal
  filter_upwards [hl,eventually_ge_atTop (0 : ℝ)] with x hl hx
  let τ := ruinTime X x (fun _ _ => 0) w
  have HD := (hw.2 x _ (hG x hx).1 ((hG x hx).2.2.1 w) ((hG x hx).2.2.2 w)).1
  refine HD.trans (mul_le_mul_of_nonneg_right ?_ hw.1)
  change (if τ = ⊤ then 0 else _) ≤ _
  split_ifs with hτ
  · exact Real.exp_nonneg _
  · apply Real.exp_le_exp.mpr
    have hc : T ≤ τ.toReal := by
      simpa [Real.coe_toNNReal T hT] using ENNReal.toReal_mono hτ hl
    exact mul_le_mul_of_nonpos_left hc (by linarith)
