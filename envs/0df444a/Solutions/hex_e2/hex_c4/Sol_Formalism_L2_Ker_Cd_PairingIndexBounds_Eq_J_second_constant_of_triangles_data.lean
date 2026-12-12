-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J.second_constant_of_triangles_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T05:02:20.210511+00:00
-- url     : https://prove2.me/submissions/e13a26c0-585a-451f-b5c1-5cef7a1a106c

import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JNoEig
import Definitions.hex_f9.hex_22.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JNormOne
import Definitions.hex_a2.hex_e6.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SecondConstantOfTrianglesData
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a1.hex_e8.Thm_Formalism_L2_Ker_Base_thZeroMem
import Theorems.hex_47.hex_dc.Thm_Formalism_L2_Ker_Cd_Base_thZeroMem
import Theorems.hex_d5.hex_ec.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_J2at_mul
import Theorems.hex_39.hex_4b.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_J2at_of_ne
import Theorems.hex_68.hex_da.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_split_host
import Theorems.hex_48.hex_50.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_iopSelf
import Theorems.hex_54.hex_3f.Thm_Formalism_L2_Ker_Cd_mem_ThSp_of
import Theorems.hex_b9.hex_c9.Thm_Formalism_L2_Ker_mem_ThSp_of
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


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
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {B : Cd.Base D cc δ}
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
theorem _root_.solution (hS : B.StdOK) (hL : B.LatAll) (hTR : Tr0R D B.tor) (hG : GaussRow B)
    (hLat : ∀ N N', Even N → Even N' → Lat0IsLat B N N') (hSp : ∀ N N', Even N → Even N' → B.ThZeroSpans N N') : J2 B := by
  intro N N' γ' hN hN'
  obtain ⟨γ₁, γ₂, rfl, h1, h2⟩ := split_host D γ'
  have h0 := Formalism.L2.Ker.Cd.Base.thZeroMem B hS N N'
  have key := J2at_mul hL hTR hN hN' h0 γ₁ γ₂
    (J2at_of_ne hS hL hG hN hN' (hLat N N' hN hN') (hSp N N' hN hN') γ₁ h1)
    (J2at_of_ne hS hL hG hN hN' (hLat N N' hN hN') (hSp N N' hN hN') γ₂ h2)
  have hhalf : B.thHalf N N' (StandardLatticesGL3.stdL D N) = B.thZero N N' := by
    unfold Formalism.L2.Ker.Cd.Base.thHalf
    exact iopSelf D B.tor N N' _ _ (Formalism.L2.Ker.Cd.mem_ThSp_of D B.tor _ _ h0)
  unfold J2at at key
  unfold Formalism.L2.Ker.Cd.Base.thMoved
  rw [hhalf]
  exact key
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
