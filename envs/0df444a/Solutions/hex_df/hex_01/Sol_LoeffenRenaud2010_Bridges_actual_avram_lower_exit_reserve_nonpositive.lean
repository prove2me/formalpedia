-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_avram_lower_exit_reserve_nonpositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:55:10.538561+00:00
-- url     : https://prove2.me/submissions/bf75591f-081e-4bc2-8e2f-5a46acb95d50

import Theorems.hex_65.hex_d0.Thm_LoeffenRenaud2010_Bridges_lower_exit_terminal_nonpositive
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (w : Ω) (t : ℝ≥0)
    (ht : Kyprianou.Ch08.tauMinus X.X (-x) w = (t : ℝ≥0∞)) :
    x + X.X t w ≤ 0 := by
  apply LoeffenRenaud2010.Bridges.lower_exit_terminal_nonpositive (fun s => x + X.X s w) t
    (continuousWithinAt_const.add (X.rightCont w t))
  rw [← ht]
  unfold Kyprianou.Ch08.tauMinus
  congr 1
  ext r
  constructor <;> rintro ⟨u,hu,hur,hut⟩ <;> exact ⟨u,hu,hur,by linarith⟩
