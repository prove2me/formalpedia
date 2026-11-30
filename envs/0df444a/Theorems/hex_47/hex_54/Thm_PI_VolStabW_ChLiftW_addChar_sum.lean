-- Prove2me | Theorems.hex_47.hex_54.Thm_PI_VolStabW_ChLiftW_addChar_sum
-- name    : PI.VolStabW.ChLiftW.addChar_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T05:41:54.23137+00:00
-- url     : https://prove2.me/theorems/47540717-1b70-4db2-93c2-cdb37d0b77fb
-- title:
--   Ch Lift W: add Char sum
-- statement:
--   The Ch Lift W construction uses the add Char sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilStabilizerVolume/LocDensChLift.lean#L115-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilStabilizerVolume/LocDensChLift.lean#L115-L120

import Mathlib
import Definitions.hex_e4.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensSAChar
import Definitions.hex_b9.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensChLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Complex
open PI PI.VolStabW
open PI.VolStabW.ChLiftW

theorem PI.VolStabW.ChLiftW.addChar_sum {ι A : Type*} [AddCommMonoid A] (χ : AddChar A ℂ) (s : Finset ι) (f : ι → A) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by sorry
