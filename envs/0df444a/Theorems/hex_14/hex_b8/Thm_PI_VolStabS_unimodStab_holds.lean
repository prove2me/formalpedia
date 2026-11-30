-- Prove2me | Theorems.hex_14.hex_b8.Thm_PI_VolStabS_unimodStab_holds
-- name    : PI.VolStabS.unimodStab_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:05:58.684757+00:00
-- url     : https://prove2.me/theorems/14b8c92b-39c1-5682-ab28-d9fa0da3e2b3
-- title:
--   Vol Stab S: unimod Stab holds
-- statement:
--   The Vol Stab S construction uses the unimod Stab holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/UnimodStab.lean#L113-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/UnimodStab.lean#L113-L133

import Mathlib
import Definitions.hex_7a.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_VolStabFromSWS
import Definitions.hex_98.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_Unimod
import Definitions.hex_f2.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InvInvSt
import Definitions.hex_70.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnimodStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open MeasureTheory Measure Topology Set Function
open scoped Pointwise ENNReal NNReal
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub PI.VolFromSW PI.AdicCompletionValuation NumberField
open scoped TensorProduct

theorem PI.VolStabS.unimodStab_holds : UnimodStab := by sorry
