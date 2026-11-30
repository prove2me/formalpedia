-- Prove2me | Theorems.hex_19.hex_78.Thm_PI_FlagFrameDeterminants_prod_zpow_frame
-- name    : PI.FlagFrameDeterminants.prod_zpow_frame
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:43:38.926881+00:00
-- url     : https://prove2.me/theorems/19789071-3ce4-584e-9286-ac65d91bd925
-- title:
--   Flag Frame Determinants: prod zpow frame
-- statement:
--   The Flag Frame Determinants construction uses the prod zpow frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FrameDeterminant/FrameA.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FrameDeterminant/FrameA.lean#L41-L51

import Mathlib
import Definitions.hex_b8.hex_97.Def_Formalism_PeriodIntegrals_TripleFrameDeterminant
import Definitions.hex_7d.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_LocalDet
import Definitions.hex_48.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PI PI.FlagFrameDeterminants
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T T' : E}

theorem PI.FlagFrameDeterminants.prod_zpow_frame (N : ℝ) (hN : N ≠ 0) (r : ℕ) :
    ∀ j : ℕ, j ≤ r → ∏ a : Fin j, (N ^ (-((r : ℤ) - (a : ℕ)))) ^ 2 = N ^ (-(2 * (frameExp r j : ℤ)))
  := by sorry
