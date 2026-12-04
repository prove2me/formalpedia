-- Prove2me | Theorems.hex_2b.hex_80.Thm_PI_VolStabS_idxH_holds
-- name    : PI.VolStabS.idxH_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:43:30.740281+00:00
-- url     : https://prove2.me/theorems/2b8098ae-bbc8-5346-b345-76d7613f00fe
-- title:
--   Vol Stab S: idx H holds
-- statement:
--   The Vol Stab S construction uses the idx H holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensIdxF.lean#L12-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/LocDensIdxF.lean#L12-L78

import Mathlib
import Definitions.hex_6d.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensIdxE
import Definitions.hex_51.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensIdxF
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
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
  IsLocalRing IdxHW

theorem PI.VolStabS.idxH_holds : IdxH := by sorry
