-- Prove2me | solution 1 for P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_area_pos__258334e76b6d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T13:52:44.728619+00:00
-- url     : https://prove2.me/submissions/77a48c7b-cf84-4a23-afae-c9f058b811ce

import Definitions.hex_de.hex_46.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ConstCopies
import Definitions.hex_0c.hex_20.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MemSmulLat
import Definitions.hex_7a.hex_11.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MemStandardThetaLatticeIffAdelicIdeal
import Theorems.hex_1e.hex_23.Thm_Formalism_L2_Ker_Base_areaOK
import Theorems.hex_48.hex_bd.Thm_Formalism_L2_Ker_Cd_Base_areaOK
import Theorems.hex_33.hex_5e.Thm_Formalism_L2_Th1_F_areaPos_thm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Car}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Cd.Base D cc δ)
include B
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
theorem _root_.solution : 0 < TaylorLogMetric.area (TaylorLogMetric.tor0 D cc δ).abelian₂ := by
  have := B.areaOK
  unfold Cd.Base.AreaOK at this
  show 0 < TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ)
  rw [this]
  exact Formalism.L2.Th1.F.areaPos_thm B.L
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
