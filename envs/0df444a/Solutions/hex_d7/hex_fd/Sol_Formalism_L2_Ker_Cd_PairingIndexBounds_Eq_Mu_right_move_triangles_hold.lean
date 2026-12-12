-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.Mu.right_move_triangles_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:01:57.209821+00:00
-- url     : https://prove2.me/submissions/c58ea6f2-1ec6-49ca-aa28-3fb826843c3e

import Definitions.hex_16.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MuConc
import Definitions.hex_f0.hex_f4.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MuFinal
import Theorems.hex_23.hex_08.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_muOneR_of
import Theorems.hex_5c.hex_04.Thm_Formalism_L2_Ker_Base_latAll
import Theorems.hex_d8.hex_24.Thm_Formalism_L2_Ker_Cd_Base_latAll
import Theorems.hex_33.hex_36.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_right_move_triangles_of_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.Mu
open Formalism.L2.PairingIndexBounds.Eq.Mu Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Car}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.Mu
theorem _root_.solution (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (h0 : δ ≠ 0) (B : Cd.Base D cc δ)
    (hS : B.StdOK) : Tr0R D B.tor :=
  right_move_triangles_of_unit (B.latAll hcc hδ h0) (muOneR_of hcc hδ h0 B hS)
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.Mu
