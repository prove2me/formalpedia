-- Prove2me | Theorems.hex_40.hex_1a.Thm_GlobalTheory_rootDiscr_le_of_intermediateField
-- name    : GlobalTheory.rootDiscr_le_of_intermediateField
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:34:02.260223+00:00
-- url     : https://prove2.me/theorems/401a7908-68f5-5128-9049-b7741bca40f4
-- title:
--   Global Theory: root Discr le of intermediate Field
-- statement:
--   The Global Theory construction uses the root Discr le of intermediate Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsLogRootDiscSubLogHostPrimeLe.lean#L9-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsLogRootDiscSubLogHostPrimeLe.lean#L9-L41

import Mathlib
import Definitions.hex_b4.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticSubfieldRootDiscriminant
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_ba.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLogRootDiscSubLogHostPrimeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.AllWt GlobalTheory.FlatLine
open GlobalTheory

theorem GlobalTheory.rootDiscr_le_of_intermediateField {E : Type} [Field E] [NumberField E]
    (K : IntermediateField ℚ E) : rootDiscr K ≤ rootDiscr E := by sorry
