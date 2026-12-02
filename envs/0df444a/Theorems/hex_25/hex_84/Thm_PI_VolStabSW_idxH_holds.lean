-- Prove2me | Theorems.hex_25.hex_84.Thm_PI_VolStabSW_idxH_holds
-- name    : PI.VolStabSW.idxH_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:47:29.766738+00:00
-- url     : https://prove2.me/theorems/25844db0-a681-5ce7-a8cd-dda6f6f4dbfa
-- title:
--   Vol Stab SW: idx H holds
-- statement:
--   The Vol Stab SW construction uses the idx H holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensIdxF.lean#L12-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerOrbitVolume/LocDensIdxF.lean#L12-L64

import Mathlib
import Definitions.hex_86.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensIdxE
import Definitions.hex_68.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensIdxF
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
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
  IsLocalRing IdxHW

theorem PI.VolStabSW.idxH_holds : IdxH := by sorry
