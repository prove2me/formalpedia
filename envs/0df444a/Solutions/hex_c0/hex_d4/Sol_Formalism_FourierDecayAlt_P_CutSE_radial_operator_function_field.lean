-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.radial_operator_function_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:43:32.459824+00:00
-- url     : https://prove2.me/submissions/7deffdad-c1cc-4a65-980d-353ac6f22966

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_b7.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStable
import Definitions.hex_12.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAsm
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_51.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDOpFF
import Theorems.hex_0f.hex_86.Thm_Formalism_FourierDecayAlt_P_CutSE_ffl_om_eq
import Theorems.hex_67.hex_a0.Thm_Formalism_FourierDecayAlt_P_B4_ckOn_mono
import Theorems.hex_9f.hex_d6.Thm_Formalism_FourierDecayAlt_P_B5_GV_closed
import Theorems.hex_ab.hex_04.Thm_Formalism_FourierDecayAlt_P_B5_ckOn_mono
import Theorems.hex_76.hex_55.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_adjoint_commutation_holds
import Theorems.hex_ae.hex_cc.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_equivariant_operators_holds
import Theorems.hex_91.hex_9c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_extension_locality_holds
import Theorems.hex_ec.hex_79.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_germ_operators_holds
import Theorems.hex_32.hex_bf.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_FFS_smooth_operators_holds
import Theorems.hex_d4.hex_17.Thm_Formalism_FourierDecayAlt_P_JCx2_rma_isDom_omPlus
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_08.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_F_z_mem
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.FFS
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution : RDOpFF := by
  intro k r Wp Wq _ _ _ _ _ _ D Θ hSm hC J hJ
  rw [ffl_om_eq] at hJ ⊢
  have hDom : Q.IsDom k r D.z D.z' 0 (Q.OmPlus k r D.z D.z') :=
    Formalism.FourierDecayAlt.P.JCx2.rma_isDom_omPlus D.z_mem D.z'_mem
  have hPos : ∀ g ∈ Q.OmPlus k r D.z D.z', g ∈ B.GV k r → g ∈ B.GPos D := fun g hg hgG => ⟨hgG, hg.2⟩
  have hG' := germ_operators_holds k r Wp Wq Θ
  have hsupp : ∀ f' : B.Mat k r → (Wq →L[ℂ] Wp), tsupport f' ⊆ Q.OmPlus k r D.z D.z' →
      B.SuppIn (B.GPos D) f' := by
    intro f' hs x hx
    have hxG : x ∈ B.GV k r :=
      (Formalism.FourierDecayAlt.P.B5.GV_closed (k := k) (r := r)).closure_subset_iff.2 (fun y hy => hy.1) hx
    have hxT : x ∈ tsupport f' := closure_mono (fun y hy => hy.2) hx
    exact hPos x (hs hxT) hxG
  constructor
  · refine equivariant_operators_holds extension_locality_holds _ _ _ _ D (Q.OmPlus k r D.z D.z') (B.opApply Θ) hDom
      (fun U f₁ f₂ hU he g hg hgG => (hG'.1 U f₁ f₂ hU he g hg hgG).1) (fun c f₁ g _ => (hG'.2 c f₁ g).1)
      (fun f₁ hf hs => (smooth_operators_holds _ _ _ _ D Θ _ hDom.1 hPos hSm f₁ hf hs).1) ?_ J hJ
    intro f₁ hf _ _ p hp g hg hgG
    exact hC p hp f₁ (Formalism.FourierDecayAlt.P.B5.ckOn_mono le_top hf) g (hPos g hg hgG)
  · refine equivariant_operators_holds extension_locality_holds _ _ _ _ D (Q.OmPlus k r D.z D.z') (B.opAdj Θ) hDom
      (fun U f₁ f₂ hU he g hg hgG => (hG'.1 U f₁ f₂ hU he g hg hgG).2) (fun c f₁ g _ => (hG'.2 c f₁ g).2)
      (fun f₁ hf hs => (smooth_operators_holds _ _ _ _ D Θ _ hDom.1 hPos hSm f₁ hf hs).2) ?_ J hJ
    intro f₁ hf hc hs p hp g hg hgG
    exact adjoint_commutation_holds _ _ _ _ D Θ hSm hC f₁ hf hc (hsupp f₁ hs) p hp g (hPos g hg hgG)
end Formalism.FourierDecayAlt.P.CutSE
