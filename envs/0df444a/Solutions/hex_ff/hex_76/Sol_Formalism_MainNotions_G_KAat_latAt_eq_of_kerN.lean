-- Prove2me | solution 1 for Formalism.MainNotions.G.KAat.latAt_eq_of_kerN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:22:47.369345+00:00
-- url     : https://prove2.me/submissions/413b7194-732e-4447-b3b5-d73650598bf2

import Definitions.hex_5d.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_BasesAtSpec
import Definitions.hex_ad.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_KerLatRecTrivial
import Theorems.hex_fa.hex_82.Thm_Formalism_BasicNotions_D7_locSpan
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd
import Theorems.hex_a4.hex_45.Thm_Formalism_MainNotions_J_locSpan
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.MainNotions.G.CmpJ
open Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.UG
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.KAat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {D : D7}
namespace Formalism.MainNotions.G.KAat
theorem _root_.solution (fd : FData X D) (j : ℕ) (La Lb : X.Lt j) (v : X.Pl) (ρ : D.host.E →+* X.G.P.Qq v)
    (hk : fd.kerN j La = fd.kerN j Lb) (hf : fd.frM j La v = fd.frM j Lb v)
    (hWa : Formalism.L2.KerInert.RepTwLat.locSpan D (X.G.P.W v) ρ (fd.kerN j La) =
      (X.latAt v j La.2).map (((fd.frM j La v).mulVecLin).restrictScalars (X.G.P.W v)))
    (hWb : Formalism.L2.KerInert.RepTwLat.locSpan D (X.G.P.W v) ρ (fd.kerN j Lb) =
      (X.latAt v j Lb.2).map (((fd.frM j Lb v).mulVecLin).restrictScalars (X.G.P.W v)))
    (hM : Function.Injective (fd.frM j Lb v).mulVecLin) : X.latAt v j La.2 = X.latAt v j Lb.2 := by
  rw [hk, hWb, hf] at hWa
  exact (Submodule.map_injective_of_injective (f := ((fd.frM j Lb v).mulVecLin).restrictScalars (X.G.P.W v)) hM hWa).symm
end Formalism.MainNotions.G.KAat
