-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_lower_exit_clock_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:54:40.461361+00:00
-- url     : https://prove2.me/submissions/aa6b4da8-85c9-4144-9b5a-1ac62f859af9

import Theorems.hex_14.hex_1a.Thm_LoeffenRenaud2010_Bridges_canonical_real_path_law
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (k : ℝ) :
    Measurable (fun w => (Kyprianou.Ch08.tauMinus X.X k w : ℝ≥0∞)) := by
  obtain ⟨Z,mZ,κ,hκ,G,Y,hpath,_,_,_⟩ :=
    LoeffenRenaud2010.Bridges.canonical_real_path_law X
  letI : MeasurableSpace Z := mZ
  have hYm (t : ℝ≥0) : Measurable (Y.X t) := (Y.adapted t).mono (G.le t) le_rfl
  have hM := (Kyprianou.Ch08.StageB.strict_passage_extended_clocks_measurable
    Y.X k hYm Y.rightCont).2.comp hκ
  have he : (fun w => (Kyprianou.Ch08.tauMinus X.X k w : ℝ≥0∞)) =
      (fun z => (Kyprianou.Ch08.tauMinus Y.X k z : ℝ≥0∞)) ∘ κ := by
    funext w
    simp only [Function.comp_apply, Kyprianou.Ch08.tauMinus, hpath]
  rw [he]
  exact hM
