-- Prove2me | solution 1 for GlobalTheory.Amp.Model.eset_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:55:06.458286+00:00
-- url     : https://prove2.me/submissions/3b7c6953-7fdd-4847-97a0-84098c44525c

import Mathlib
import Definitions.hex_65.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UpperOff
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CmHalfIntegralGeneratorMemAlgebraicClosure
import Theorems.hex_8f.hex_8d.Thm_GlobalTheory_Amp_Model_xx_mem
import Theorems.hex_82.hex_f6.Thm_GlobalTheory_Amp_Model_yv_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Model
namespace GlobalTheory.Amp.Model
theorem _root_.solution : ∃ R₀ : ℝ, (Eset 2 1 z0 z1 sw R₀ (3 / 4)).Nonempty := by
  refine ⟨max (Sg 2 1 z1 xx) (Sg 2 1 z0 (sw * xx)), Matrix.of.symm xx, xx_mem, le_max_left _ _, le_max_right _ _, ?_, ?_⟩
  · show 3 / 4 < Yv 2 1 z0 z1 sw xx
    rw [yv_eq]; norm_num
  · show Yv 2 1 z0 z1 sw xx ≤ _
    rw [yv_eq]; norm_num
end GlobalTheory.Amp.Model
