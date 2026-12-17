-- Prove2me | solution 1 for GlobalTheory.T.graded_gram_dual_reverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:43:44.242484+00:00
-- url     : https://prove2.me/submissions/1860da67-c2cb-45de-b03c-49df9949884e

import Mathlib
import Definitions.hex_af.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramDualReverse
import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_8f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramDualReverseStatement
import Theorems.hex_06.hex_99.Thm_GlobalTheory_DualRevGraded_gradedGram_dualRev_re
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HermFrame GlobalTheory.GradedNorm GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ), M.PosDef → ∀ k : Fin q, (GlobalTheory.HermFrame.gradedGram (GlobalTheory.CurvInterp.dualRev Mᵀ) k () ()).re = (GlobalTheory.GradedNorm.grSq M (Fin.rev k))⁻¹ := by
  first | exact @GlobalTheory.DualRevGraded.gradedGram_dualRev_re | exact GlobalTheory.DualRevGraded.gradedGram_dualRev_re | (intros; apply GlobalTheory.DualRevGraded.gradedGram_dualRev_re <;> assumption)
end _root_.GlobalTheory.T
