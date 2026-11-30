-- Prove2me | Theorems.hex_12.hex_b8.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Theorem_C_of_open
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.Theorem_C_of_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:53:53.316402+00:00
-- url     : https://prove2.me/theorems/12b8b516-2e8f-5501-834e-258f01757421
-- title:
--   Crystalline Lifting Inputs: Theorem C of open
-- statement:
--   The Crystalline Lifting Inputs construction uses the Theorem C of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L329-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L329-L331

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Theorems.hex_e3.hex_df.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Theorem_C_of_open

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

theorem Formalism.MainNotions.CrystallineLiftingInputs.Theorem_C_of_open (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (C CA CB CK : ℝ) (h10 : adm10 D HW F CA CB CK)
    (h : Formalism.MainNotions.RamifiedCoefficientChains.openKR D HW F (fun m => 1 ≤ m) C) : aux₃ D HW F C := by sorry
