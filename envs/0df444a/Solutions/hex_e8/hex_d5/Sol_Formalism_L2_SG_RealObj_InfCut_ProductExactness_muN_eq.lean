-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.ProductExactness.muN_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:02:41.939971+00:00
-- url     : https://prove2.me/submissions/5065be52-f23c-4a98-b31d-90f3d8bb52d9

import Mathlib
import Definitions.hex_2e.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProdFormula
import Definitions.hex_a9.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HaarSubIsHaarS
import Definitions.hex_df.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FrameLocX
import Definitions.hex_f5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NGClosed
import Definitions.hex_6d.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NinfGClosed
import Theorems.hex_d8.hex_57.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_NinfG_coe
import Theorems.hex_52.hex_d6.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_NinfG_closed
import Theorems.hex_f9.hex_ca.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_PiM_pi_conc
import Theorems.hex_1b.hex_31.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_PiM_pi_map_mul_left
import Theorems.hex_d8.hex_62.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_PiM_pi_ne_zero
import Theorems.hex_68.hex_85.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_PiM_uniq_on_closed
import Theorems.hex_93.hex_f5.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_haarSub_isHaarS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.RealObj.InfCut.ProductExactness
theorem _root_.solution (u : D.what₂.Word) : ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ∞ ∧ X.muN u = κ • Measure.pi (muNv X u) := by
  obtain ⟨hσ, h0, hc, hi⟩ := X.muN_haar u
  haveI := hσ
  have hv : ∀ v, IsHaarS (NGv X u v : Set (Formalism.REAL.UJ (X.B.I.ε v))) (muNv X u v) :=
    fun v => haarSub_isHaarS _ _
  have hc' : X.muN u (NinfG X u : Set X.B.I.Ginf)ᶜ = 0 := by rw [NinfG_coe]; exact hc
  have hi' : ∀ h ∈ NinfG X u, (X.muN u).map (fun x => h * x) = X.muN u := by
    intro h hh
    apply hi
    rw [← NinfG_coe]
    exact hh
  refine PiM.uniq_on_closed (NinfG X u) (NinfG_closed X u) (X.muN u) (Measure.pi (muNv X u)) hc' ?_ hi' ?_ h0
    (PiM.pi_ne_zero _ fun v => (hv v).1.2.1)
  · show Measure.pi (muNv X u) (Set.univ.pi fun v => (NGv X u v : Set (Formalism.REAL.UJ (X.B.I.ε v))))ᶜ = 0
    exact PiM.pi_conc _ _ fun v => (hv v).1.2.2.1
  · intro g hg
    exact PiM.pi_map_mul_left _ g fun v => (hv v).1.2.2.2 (g v) ((Subgroup.mem_pi _).mp hg v (Set.mem_univ v))
end Formalism.L2.SG.RealObj.InfCut.ProductExactness
