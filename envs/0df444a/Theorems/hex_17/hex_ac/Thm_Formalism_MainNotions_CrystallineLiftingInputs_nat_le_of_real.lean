-- Prove2me | Theorems.hex_17.hex_ac.Thm_Formalism_MainNotions_CrystallineLiftingInputs_nat_le_of_real
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.nat_le_of_real
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:18:01.248404+00:00
-- url     : https://prove2.me/theorems/17acea84-cf97-51a1-bf6d-1820283e97f3
-- title:
--   Crystalline Lifting Inputs: nat le of real
-- statement:
--   The Crystalline Lifting Inputs construction uses the nat le of real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L103-L107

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

theorem Formalism.MainNotions.CrystallineLiftingInputs.nat_le_of_real {e t c : ℕ} {x : ℝ} (ht : (t : ℝ) ≤ e * max 0 x) (hx : x ≤ c) :
    t ≤ e * c := by sorry
