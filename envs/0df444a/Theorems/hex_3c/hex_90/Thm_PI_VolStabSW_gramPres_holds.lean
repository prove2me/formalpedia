-- Prove2me | Theorems.hex_3c.hex_90.Thm_PI_VolStabSW_gramPres_holds
-- name    : PI.VolStabSW.gramPres_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:24:57.144159+00:00
-- url     : https://prove2.me/theorems/3c900da2-7293-4dc2-af7e-56241de7a403
-- title:
--   Vol Stab SW: gram Pres holds
-- statement:
--   The Vol Stab SW construction uses the gram Pres holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/TopoGram.lean#L31-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/TopoGram.lean#L31-L42

import Mathlib
import Definitions.hex_8c.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_NuInvLoc
import Definitions.hex_36.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabSW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW Matrix
open scoped TensorProduct

theorem PI.VolStabSW.gramPres_holds : GramPres := by sorry
