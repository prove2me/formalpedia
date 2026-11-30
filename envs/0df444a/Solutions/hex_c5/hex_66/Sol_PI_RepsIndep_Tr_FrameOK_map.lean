-- Prove2me | solution 1 for PI.RepsIndep.Tr.FrameOK_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:18:45.831388+00:00
-- url     : https://prove2.me/submissions/2ae23bd0-ab52-44fc-a578-6c2bc34171e8

import Definitions.hex_e5.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_IsFixedConvMap
import Definitions.hex_c8.hex_e5.Def_Formalism_PeriodIntegrals_RepsIndep
import Definitions.hex_58.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_FrameOKMap
import Theorems.hex_aa.hex_6e.Thm_PI_RepsIndep_Tr_XS_map
import Theorems.hex_ef.hex_b9.Thm_PI_RepsIndep_Tr_IsFixedConv_map
import Theorems.hex_43.hex_56.Thm_PI_RepsIndep_Tr_XLam_mapL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.RepsIndep PI.RepsIndep.Tr
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.UniformConstantsAndStatements
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace PI.RepsIndep.Tr
theorem _root_.solution {T' : D.host.E} {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    {Λ : Submodule (𝓞 D.host.E) (VS D).V} {F' : LFlag (VS D) D.R.rS T'} (h : FrameOK D Λ F') :
    FrameOK D (Formalism.HermitianLatticesTheory.gmap γ Λ) (mapL γ hγ F') := by
  unfold FrameOK at h ⊢
  refine ⟨IsFixedConv_map hγ h.1, ?_⟩
  rw [XLam_mapL hγ, h.2]
  exact (XS_map hγ F'.fl).symm
end PI.RepsIndep.Tr
