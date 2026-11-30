-- Prove2me | solution 1 for PI.VolStabSW.lbInf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:02:33.900198+00:00
-- url     : https://prove2.me/submissions/fde641a6-878d-455b-b0c6-eb2d0ea2f33d

import Mathlib
import Definitions.hex_c3.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensPos
import Definitions.hex_bd.hex_68.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LBSubm
import Definitions.hex_11.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensInfAll
import Definitions.hex_77.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_DensInfSS
import Definitions.hex_a5.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ArchPosHolds
import Theorems.hex_fe.hex_66.Thm_PI_VolStabSW_lbInf_of
import Theorems.hex_b5.hex_1c.Thm_PI_VolStabSW_coordInf_of
import Theorems.hex_05.hex_ba.Thm_PI_VolStabSW_freeSurj_of
import Theorems.hex_b3.hex_15.Thm_PI_VolStabSW_quadCoord_holds
import Theorems.hex_e2.hex_b5.Thm_PI_VolStabSW_semisimpleTens_holds
import Theorems.hex_3e.hex_7b.Thm_PI_VolStabSW_submLB_holds
import Theorems.hex_76.hex_18.Thm_PI_VolStabSW_tensR_holds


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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
  Filter Topology Set LocPosW
open scoped TensorProduct ENNReal
namespace PI.VolStabSW
theorem _root_.solution : LBInf :=
  lbInf_of (coordInf_of quadCoord_holds tensR_holds (freeSurj_of semisimpleTens_holds))
    submLB_holds
end PI.VolStabSW
