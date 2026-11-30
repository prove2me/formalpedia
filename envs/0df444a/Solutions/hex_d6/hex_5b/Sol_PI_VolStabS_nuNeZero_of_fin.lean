-- Prove2me | solution 1 for PI.VolStabS.nuNeZero_of_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:03:56.579948+00:00
-- url     : https://prove2.me/submissions/7888c391-8708-4536-a368-5575af5abf52

import Mathlib
import Definitions.hex_c3.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_UnfoldMain
import Definitions.hex_6b.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNeSt
import Definitions.hex_1a.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_ExStabNu
import Definitions.hex_b5.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_PosNear
import Definitions.hex_2b.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuNePos
import Theorems.hex_77.hex_21.Thm_PI_VolStabS_thetaPos_of
import Theorems.hex_17.hex_b3.Thm_PI_VolStabS_nuNeZero_of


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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW Set
open scoped TensorProduct ENNReal Pointwise
namespace PI.VolStabS
theorem _root_.solution (hFin : ThetaFin) (hS : SWeqOm) (hW : Witt) (hI : InvInv) (hMO : MeasOrb)
    (hMG : MeasGrp) (hTN : TestNear) : NuNeZero :=
  nuNeZero_of hS (thetaPos_of hFin hW hI hMO hMG hTN)
end PI.VolStabS
