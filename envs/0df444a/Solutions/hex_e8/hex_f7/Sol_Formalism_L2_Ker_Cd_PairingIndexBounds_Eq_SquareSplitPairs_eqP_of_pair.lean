-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SquareSplitPairs.eqP_of_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:33:04.756475+00:00
-- url     : https://prove2.me/submissions/9e1b1a6f-f3d8-4de7-abe7-47441548af27

import Definitions.hex_b5.hex_ef.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqLMain
import Definitions.hex_2a.hex_e0.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_PolFamInhabited
import Definitions.hex_95.hex_1d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqLTop
import Theorems.hex_9d.hex_c8.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_left_move_triangles_hold
import Theorems.hex_d7.hex_fd.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_right_move_triangles_hold
import Theorems.hex_be.hex_1d.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Sq_eqP_of_split
import Theorems.hex_97.hex_09.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_SquareSplitPairs_sqSplit_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SquareSplitPairs
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SquareSplitPairs
theorem _root_.solution (B : Cd.Base D cc δ) (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hδ0 : δ ≠ 0)
    (hS : B.StdOK) (χ : TaylorLogMetric.IdE D → ℂ) (hχ : TaylorLogMetric.IsChi D χ) (hP : SplitPair D) : B.EqP χ := by
  exact Sq.eqP_of_split B hcc hδ hδ0 hS χ hχ (sqSplit_of B hcc hδ hδ0 hP)
    (Mu.left_move_triangles_hold hcc hδ hδ0 B hS) (Mu.right_move_triangles_hold hcc hδ hδ0 B hS)
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.SquareSplitPairs
