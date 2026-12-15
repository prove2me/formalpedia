-- Prove2me | solution 1 for QKD.GLLP.entropyGap_add_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:29:36.739295+00:00
-- url     : https://prove2.me/submissions/0b1c318d-e972-4cf9-96d6-3e3677a32005

import Mathlib
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99
import Theorems.hex_70.hex_ab.Thm_QKD_GLLP_entropyGap_spec

open QAlgorithms
open QAlgorithms.Papers.Independent.Intake100.P99
open Real Set

theorem solution (delta epsilon : ℝ) (h0 : 0 ≤ delta) (h1 : delta ≤ 1 / 2)
    (heps : 0 < epsilon) (hle : entropyGap delta + epsilon ≤ 1 / 2) :
    binEntropy2 delta + binEntropy2 (1 / 2 - (entropyGap delta + epsilon)) < 1 := by
  obtain ⟨hf0, hf1, hsum⟩ :=
    (QKD.GLLP.entropyGap_spec delta h0 h1 (entropyGap delta)).mpr rfl
  have hlt : binEntropy2 (1 / 2 - (entropyGap delta + epsilon))
      < binEntropy2 (1 / 2 - entropyGap delta) := by
    have hmem1 : (1:ℝ) / 2 - (entropyGap delta + epsilon) ∈ Icc (0:ℝ) 2⁻¹ := by
      constructor <;> [linarith; (norm_num; linarith)]
    have hmem2 : (1:ℝ) / 2 - entropyGap delta ∈ Icc (0:ℝ) 2⁻¹ := by
      constructor <;> [linarith; (norm_num; linarith)]
    have h := Real.binEntropy_strictMonoOn hmem1 hmem2 (by linarith)
    have hlog : (0:ℝ) < Real.log 2 := Real.log_pos one_lt_two
    simp only [binEntropy2]
    gcongr
  linarith [hsum]
