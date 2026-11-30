-- Prove2me | solution 1 for Formalism.L2.Th1.A.cube_two_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T13:01:25.071664+00:00
-- url     : https://prove2.me/submissions/241fe5bb-d490-4fb5-a7ac-bd7b117c9c25

import Definitions.hex_f7.hex_45.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementI
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_9e.hex_52.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FormalGroupConstCoeffZero
import Theorems.hex_45.hex_86.Thm_Formalism_L2_Th1_A_CubeR_map_quadratic_lhs
import Theorems.hex_dd.hex_fa.Thm_Formalism_L2_Th1_A_CubeR_map_diff2
import Theorems.hex_44.hex_2d.Thm_Formalism_L2_Th1_A_CubeR_two_univ
import Theorems.hex_c4.hex_75.Thm_Formalism_L2_Th1_A_Fgl1_fgl_map
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a4.hex_ca.Thm_Formalism_L2_Th1_A_Univ_map_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u v
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open CubeR Univ
namespace Formalism.L2.Th1.A
theorem _root_.solution : CubeTwoR.{u} := by
  intro R _ W
  obtain ⟨c, hc, h⟩ := two_univ
  refine ⟨MvPowerSeries.map (φ_of W) c, ?_, ?_⟩
  · rw [MvPowerSeries.constantCoeff_map, hc, map_neg, map_one]
  · have := congrArg (MvPowerSeries.map (φ_of W)) h
    rw [map_mul, map_mul, map_quadratic_lhs, map_diff2, Fgl1.fgl_map, map_eq] at this
    exact this
end Formalism.L2.Th1.A
