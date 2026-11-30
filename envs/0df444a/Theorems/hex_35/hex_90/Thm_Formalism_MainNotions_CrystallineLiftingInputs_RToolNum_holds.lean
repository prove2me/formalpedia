-- Prove2me | Theorems.hex_35.hex_90.Thm_Formalism_MainNotions_CrystallineLiftingInputs_RToolNum_holds
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.RToolNum_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:02:38.38106+00:00
-- url     : https://prove2.me/theorems/35907485-ca0a-5060-8cec-553269e44143
-- title:
--   Crystalline Lifting Inputs: RTool Num holds
-- statement:
--   The Crystalline Lifting Inputs construction uses the RTool Num holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L388-L457
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L388-L457

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.CrystallineLiftingInputs.RToolNum_holds {l : ℕ} [Fact l.Prime] (P : LocPrime l) (H : LocHW l P) (K LL : FinExt l)
    (hg : Good K 1 LL) (hCA : Formalism.MainNotions.LiftingTheory.CaseA (H.W K 1 LL hg)) : RToolNum (H.W K 1 LL hg) := by sorry
