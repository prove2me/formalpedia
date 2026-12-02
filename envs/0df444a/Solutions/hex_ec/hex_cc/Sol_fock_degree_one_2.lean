-- Prove2me | solution 2 for fock_degree_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:04:05.314252+00:00
-- url     : https://prove2.me/submissions/f918c36d-eb27-4008-9054-b6b43cf3881b

import Definitions.hex_2f.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_OneDegOfHalves
import Definitions.hex_41.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_EqZeroOfFockInnerSelfRe
import Definitions.hex_8a.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_FockOperatorsKernel
import Definitions.hex_44.hex_1d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_ExistsMonomialWeight
import Definitions.hex_f7.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_SameBlockOfPosC
import Definitions.hex_b3.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_RedOps
import Definitions.hex_9c.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_KernelHarmonic
import Definitions.hex_b1.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_HighestWeightExists
import Definitions.hex_0f.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockDegreeOne_KroneckerOneRightSwap
import Definitions.hex_45.hex_35.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FockOneDeg
import Theorems.hex_c0.hex_29.Thm_PI_FockOneDegW_Core_hwHarmDeg_of
import Theorems.hex_33.hex_04.Thm_PI_FockOneDegW_Swap_fock_swap_groups
import Theorems.hex_58.hex_e5.Thm_PI_FockOneDegW_fock_inner_facts
import Theorems.hex_d7.hex_27.Thm_PI_FockOneDegW_fock_kernel_adjoint
import Theorems.hex_ec.hex_40.Thm_PI_FockOneDegW_fock_operators_kernel
import Theorems.hex_7f.hex_b2.Thm_PI_FockOneDegW_harmIff
import Theorems.hex_4a.hex_74.Thm_PI_FockOneDegW_harmonic_submodule
import Theorems.hex_a2.hex_88.Thm_PI_FockOneDegW_highest_weight_harmonic
import Theorems.hex_c2.hex_7a.Thm_PI_FockOneDegW_hwExist
import Theorems.hex_ea.hex_21.Thm_PI_FockOneDegW_kernel_harmonic
import Theorems.hex_70.hex_15.Thm_PI_FockOneDegW_kernel_highest_weight
import Theorems.hex_09.hex_3d.Thm_PI_FockOneDegW_oneDeg_of
import Theorems.hex_a8.hex_01.Thm_PI_FockOneDegW_reduction_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.FockDegreeTwoParts.OneDeg :=
  PI.FockOneDegW.oneDeg_of
    (PI.FockOneDegW.Core.hwHarmDeg_of PI.FockOneDegW.fock_operators_kernel PI.FockOneDegW.harmIff)
    (PI.FockOneDegW.reduction_of PI.FockOneDegW.fock_inner_facts PI.FockOneDegW.kernel_highest_weight
      PI.FockOneDegW.kernel_harmonic PI.FockOneDegW.highest_weight_harmonic PI.FockOneDegW.harmonic_submodule
      PI.FockOneDegW.fock_kernel_adjoint PI.FockOneDegW.hwExist)
    PI.FockOneDegW.Swap.fock_swap_groups
