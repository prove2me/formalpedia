-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabCount.LeviAlg.psiE_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:53:50.164882+00:00
-- url     : https://prove2.me/submissions/4348c75e-6807-486d-9157-6b28d6356641

import Definitions.hex_b5.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviSteps
import Definitions.hex_20.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviAlg
import Theorems.hex_53.hex_d9.Thm_Formalism_L2_SG_Pf_SlabCount_LeviAlg_mem_LW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Full
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.SlabCount.LeviAlg
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.SlabCount.LeviAlg
theorem _root_.solution {σ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hσ : Gd X u' σ) (hσ' : Gd X u' σ⁻¹)
    {Λ : Submodule (𝓞 D.host.E) (VS D).V} (hΛ : Formalism.HermitianLatticesTheory.gmap σ Λ = Λ) :
    Formalism.HermitianLatticesTheory.gmap (psiE σ hσ hσ') (LW X u' Λ) ≤ LW X u' Λ := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨x, hxΛ, hxo, hxw⟩ := mem_LW.1 hw
  have hσx : σ x ∈ Λ := by
    rw [← hΛ]; exact ⟨x, hxΛ, rfl⟩
  refine mem_LW.2 ⟨σ x, hσx, gd_orth hσ hσ' hxo, ?_⟩
  show piWL X u' (σ x) = piWL X u' (σ w)
  rw [← hxw, gd_piW hσ hxo]
end Formalism.L2.SG.Pf.SlabCount.LeviAlg
