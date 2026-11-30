-- Prove2me | solution 1 for GlobalTheory.T.lintegral_cutoffGramBoundMixedBlock_rankFour_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:05:22.420151+00:00
-- url     : https://prove2.me/submissions/7cbee46f-469b-4f62-82d2-5dafc85270e6

import Mathlib
import Definitions.hex_a5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralCutoffGramBoundMixedBlockRankFourLtTop
import Mathlib
import Definitions.hex_18.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatEqLowMat
import Definitions.hex_3e.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralCutoffGramBoundMixedBlockRankFourLtTopStatement
import Theorems.hex_13.hex_87.Thm_GlobalTheory_IntBall_Fin4_lintegral_hB_four_lt_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD MeasureTheory GlobalTheory.IntBall
open scoped ENNReal Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ p0 : ℕ, (p0 = 1 ∨ p0 = 3) → ∫⁻ w : Low 4 → ℂ, hB p0 w < ⊤ := by
  first | exact @GlobalTheory.IntBall.Fin4.lintegral_hB_four_lt_top | exact GlobalTheory.IntBall.Fin4.lintegral_hB_four_lt_top | (intros; apply GlobalTheory.IntBall.Fin4.lintegral_hB_four_lt_top <;> assumption)
end _root_.GlobalTheory.T
