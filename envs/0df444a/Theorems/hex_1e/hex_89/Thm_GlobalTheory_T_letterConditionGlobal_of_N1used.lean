-- Prove2me | Theorems.hex_1e.hex_89.Thm_GlobalTheory_T_letterConditionGlobal_of_N1used
-- name    : GlobalTheory.T.letterConditionGlobal_of_N1used
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:17:43.98164+00:00
-- url     : https://prove2.me/theorems/1e8995f7-26ca-506d-9391-57d2b1163659
-- title:
--   T: letter Condition Global of N1used
-- statement:
--   The T construction uses the letter Condition Global of N1used property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EigenvalueProductMapsLetterLatticeOfConclusionsAStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EigenvalueProductMapsLetterLatticeOfConclusionsAStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c1.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EigenvalueProductMapsLetterLatticeOfConclusionsA
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_64.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LetterConditionGlobal
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EigenvalueProductMapsLetterLatticeOfConclusionsAStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.letterConditionGlobal_of_N1used : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), Formalism.MainNotions.DeltaInvariantLattices.DeltaInvariantNormBound D HW F Cm → Formalism.MainNotions.N.LetterConditionGlobal D HW F := by sorry
