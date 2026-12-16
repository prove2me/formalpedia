-- Prove2me | solution 1 for GlobalTheory.KFiClose.kFi_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:59:37.213096+00:00
-- url     : https://prove2.me/submissions/e748e005-51f2-4fcd-a7d8-7b9f46a8299f

import Mathlib
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_ce.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FormsPin
import Definitions.hex_6d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelOperatorMapsStabiliserEquivariantFormsStatement
import Definitions.hex_5e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassSumTermLawStabiliserTargetStatement
import Definitions.hex_e5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerTieEntire
import Definitions.hex_6c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberFormsStableOfReferenceTuple
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelClassSumsCarryChainComplexForms
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_16.hex_cf.Thm_Formalism_L2_Th1_A_Q1_second
import Theorems.hex_a0.hex_7e.Thm_GlobalTheory_KFiMu0_memberForms_stable_of_reference_tuple
import Theorems.hex_ed.hex_bd.Thm_GlobalTheory_KerTieEntire_kerTie_entire
import Theorems.hex_cf.hex_f6.Thm_GlobalTheory_T_classSum_term_law_stabiliser_target
import Theorems.hex_08.hex_bb.Thm_GlobalTheory_T_kernelOperator_maps_stabiliserEquivariant_forms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker GlobalTheory.KerJ Classical
open GlobalTheory GlobalTheory.KFiClose
namespace GlobalTheory.KFiClose
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D) (hT : GatTies D) (Gi : G.Inst D L) (Gl : G.LatInst D) (K : G.Consts) (Y : DivX D)
    (cX : ExtraC) (ex : Extra D L hT Gi Gl K Y cX) (t : KerEntTied ex), ColSide t → FormsPin t → OrbitPlaces.KFi D ex.tw := by
  intro D L hT Gi Gl K Y cX ex t hC hF
  have second : ∀ u μ, DV.Used D μ → ∀ i < D.R.m, ∀ φ ∈ (ex.tw.fm u μ).Fi i, (D.chTw u μ).K i φ ∈ (ex.tw.fm u μ).Fi (i + 1) := by
    intro u μ hμ
    obtain ⟨G, hFA, hSP⟩ := hF u μ hμ
    exact GlobalTheory.T.kernelOperator_maps_stabiliserEquivariant_forms D u (D.chTw u μ) _ _ (ex.tw.fm u μ) (t.O u μ) G hFA (t.unf u μ)
      (fun i hi c c' => GlobalTheory.KerTieEntire.kerTie_entire D L hT Gi Gl K Y cX ex t u μ i hi c c')
      (GlobalTheory.T.classSum_term_law_stabiliser_target D L hT Gi Gl K Y cX ex t hC u μ G hSP)
  have h0 : DV.Used D D.what₂.mu0 := by
    unfold DV.Used
    exact Or.inl rfl
  exact ⟨fun u i hi => GlobalTheory.KFiMu0.memberForms_stable_of_reference_tuple D ex.tw u i hi (second u _ h0 i hi), second⟩
end GlobalTheory.KFiClose
