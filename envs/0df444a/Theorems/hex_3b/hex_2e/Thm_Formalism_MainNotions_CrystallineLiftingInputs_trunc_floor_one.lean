-- Prove2me | Theorems.hex_3b.hex_2e.Thm_Formalism_MainNotions_CrystallineLiftingInputs_trunc_floor_one
-- name    : Formalism.MainNotions.CrystallineLiftingInputs.trunc_floor_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:17:28.960996+00:00
-- url     : https://prove2.me/theorems/3b2e76aa-bc6b-5555-a55a-25cd75b2c74a
-- title:
--   Crystalline Lifting Inputs: trunc floor one
-- statement:
--   The Crystalline Lifting Inputs construction uses the trunc floor one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L491-L498
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelClauseOfOpenTool.lean#L491-L498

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

theorem Formalism.MainNotions.CrystallineLiftingInputs.trunc_floor_one (A : Type) [CommRing A] (l : ℕ) [Fact l.Prime] (hl : 3 ≤ l) (X u : A)
    (M η y : ℕ) (hM : 1 ≤ M) :
    (l : A) ^ ⌊((M : ℝ) + η) / ((l : ℝ) - 1) + 1⌋₊ * (u * X * (X + (l : A)) ^ (l - 1)) ^ y ∈
      Ideal.span {(l : A) ^ eY l y, X ^ M * (X + (l : A)) ^ η} := by sorry
