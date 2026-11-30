-- Prove2me | Theorems.hex_26.hex_e5.Thm_PI_VolStabW_lbInf_of
-- name    : PI.VolStabW.lbInf_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:44:58.753894+00:00
-- url     : https://prove2.me/theorems/26e5b028-2c91-4c21-abd1-52857261e0da
-- title:
--   Vol Stab W: lb Inf of
-- statement:
--   The Vol Stab W construction uses the lb Inf of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilStabilizerVolume/ArchPosHolds.lean#L15-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WeilStabilizerVolume/ArchPosHolds.lean#L15-L82

import Mathlib
import Definitions.hex_3e.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensPos
import Definitions.hex_f6.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LBSubm
import Definitions.hex_67.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DensInfAll
import Definitions.hex_1e.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_DensInfSS
import Definitions.hex_c7.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_ArchPosHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
  Filter Topology Set LocPosW
open scoped TensorProduct ENNReal

theorem PI.VolStabW.lbInf_of (hC : CoordInf) (hS : SubmLB) : LBInf := by sorry
