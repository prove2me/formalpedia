-- Prove2me | Theorems.hex_06.hex_99.Thm_GlobalTheory_DualRevGraded_gradedGram_dualRev_re
-- name    : GlobalTheory.DualRevGraded.gradedGram_dualRev_re
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:23:39.781209+00:00
-- url     : https://prove2.me/theorems/06994f6a-961a-5408-ab18-f561c7861180
-- title:
--   Dual Rev Graded: graded Gram dual Rev re
-- statement:
--   The Dual Rev Graded construction uses the graded Gram dual Rev re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedGramDualReverse.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedGramDualReverse.lean#L21-L29

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_8a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramReEqSq
import Definitions.hex_46.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSqInverseTransposeRev
import Definitions.hex_af.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramDualReverse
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
open GlobalTheory GlobalTheory.DualRevGraded

theorem GlobalTheory.DualRevGraded.gradedGram_dualRev_re : ∀ {q : ℕ} (M : Matrix (Fin q) (Fin q) ℂ), M.PosDef → ∀ k : Fin q,
    (GlobalTheory.HermFrame.gradedGram (GlobalTheory.CurvInterp.dualRev Mᵀ) k () ()).re = (GlobalTheory.GradedNorm.grSq M (Fin.rev k))⁻¹ := by sorry
