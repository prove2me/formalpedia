-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.inner_product_translate_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:18:37.957842+00:00
-- url     : https://prove2.me/submissions/98efc4d0-7ceb-42dc-bca4-e1c4341e933d

import Definitions.hex_40.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionRightTranslateDiamond
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_eb.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusIdentitiesNoKernelOfClauses
import Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
import Theorems.hex_42.hex_85.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_frame_translate_is_orthonormal
import Theorems.hex_93.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_at_infinity_mul_inv
import Theorems.hex_41.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_adelic_value_translate
import Theorems.hex_d1.hex_c8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_complex_span_block_action_stable
import Theorems.hex_33.hex_ab.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_sesquilinear_smul_smul
import Theorems.hex_17.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_embedding_conj_compat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_36.hex_66.Thm_Formalism_L2_Col_fnOf_mul
import Theorems.hex_c8.hex_53.Thm_Formalism_L2_Col_fnOf_tr
import Theorems.hex_d7.hex_d5.Thm_Formalism_L2_Forms_CSpan_shW
import Theorems.hex_22.hex_a5.Thm_Formalism_L2_Forms_ValTied_exists_isON
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.DIV
open Formalism.GradedWeylDivisibility (blockAct)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 1000000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) (i : ℕ) (hi : i ≤ D.R.m) (c c' : (D.mem u).C.cls i)
    (γ : GL (Fin (D.R.N i)) D.host.E) (hγ : γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi))
    (x x' : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (κ : (Tf.cls i hi).lev.U)
    (hx : x'.1 = bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ * x.1 * κ.1)
    {g h : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) →
      Frames (gramC (gramN D i hi) (embT D)) → ℂ}
    (hg : g ∈ AdForms (Tf.cls i hi).lev (embT D) (lamT u i)) (hh : h ∈ AdForms (Tf.cls i hi).lev (embT D) (lamT u i)) :
    (D.fm u).ipV i c (fun z => g x' ((Tf.val i hi).eY z)) (fun z => h x' ((Tf.val i hi).eY z)) =
      (D.fm u).ipV i c' (fun z => g x ((Tf.val i hi).eY z)) (fun z => h x ((Tf.val i hi).eY z)) := by
  have hv : ∀ {k : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) →
      Frames (gramC (gramN D i hi) (embT D)) → ℂ}, k ∈ AdForms (Tf.cls i hi).lev (embT D) (lamT u i) →
      ∀ x0, ∃ P ∈ CSpan (lamT u i), fnOf (gramC (gramN D i hi) (embT D)) (shiftOf (lamT u i)) 1 P = k x0 := by
    intro k hk x0
    have := (Submodule.mem_pi.1 (Submodule.mem_inf.1 hk).2) x0 (Set.mem_univ _)
    exact Submodule.mem_map.1 this
  obtain ⟨P, hP, hPe⟩ := hv hg x
  obtain ⟨Q, hQ, hQe⟩ := hv hh x
  rcases isEmpty_or_nonempty ((D.mem u).C.Y i) with hE | hne
  · have e : ∀ k : (D.mem u).C.Y i → ℂ, k = 0 := fun k => funext fun z => isEmptyElim z
    rw [e (fun z => g x' _), e (fun z => h x' _), e (fun z => g x _), e (fun z => h x _)]
    simp
  obtain ⟨z0⟩ := hne
  obtain ⟨o, ho⟩ := (Tf.val i hi).exists_isON (embedding_conj_compat D)
  have hcs : CSpan (lamT u i) = CSpan ((D.fm u).lam i) := CSpan_shW _ _
  have hone : (fun τ => o.1 τ * (o.1 τ)⁻¹) = (1 : D.what₂.Tau → Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) ℂ) := by
    funext τ; exact Matrix.mul_nonsing_inv _ (Formalism.L2.Col.isUnit_det_fr o τ)
  obtain ⟨P0, hP0d⟩ : ∃ P0, P0 = (∏ τ, (o.1 τ).det ^ shiftOf (lamT u i) τ) • blockAct ℂ (fun τ => o.1 τ) P := ⟨_, rfl⟩
  obtain ⟨Q0, hQ0d⟩ : ∃ Q0, Q0 = (∏ τ, (o.1 τ).det ^ shiftOf (lamT u i) τ) • blockAct ℂ (fun τ => o.1 τ) Q := ⟨_, rfl⟩
  have hP0 : P0 ∈ CSpan ((D.fm u).lam i) := by
    rw [← hcs, hP0d]; exact Submodule.smul_mem _ _ (complex_span_block_action_stable _ _ hP)
  have hQ0 : Q0 ∈ CSpan ((D.fm u).lam i) := by
    rw [← hcs, hQ0d]; exact Submodule.smul_mem _ _ (complex_span_block_action_stable _ _ hQ)
  have eP : g x = fnOf (gramC (gramN D i hi) (embT D)) (shiftOf (lamT u i)) (fun τ => (o.1 τ)⁻¹) P0 := by
    rw [← hPe, hP0d, ← hone]
    exact Formalism.L2.Col.fnOf_mul _ _ (fun τ => o.1 τ) (fun τ => (o.1 τ)⁻¹) P
  have eQ : h x = fnOf (gramC (gramN D i hi) (embT D)) (shiftOf (lamT u i)) (fun τ => (o.1 τ)⁻¹) Q0 := by
    rw [← hQe, hQ0d, ← hone]
    exact Formalism.L2.Col.fnOf_mul _ _ (fun τ => o.1 τ) (fun τ => (o.1 τ)⁻¹) Q
  have hinv : ∀ τ, (o.1 τ)⁻¹ * atInf (embT D) ((γ⁻¹ : GL (Fin (D.R.N i)) D.host.E) :
      Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) τ =
      ((frameTranslate (embT D) (embedding_conj_compat D) γ hγ o).1 τ)⁻¹ := by
    intro τ
    show _ = (atInf (embT D) (γ : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) τ * o.1 τ)⁻¹
    rw [Matrix.mul_inv_rev, Matrix.inv_eq_right_inv (at_infinity_mul_inv _ γ τ)]
  have key : ∀ (k : UPts (sigD D) (gramN D i hi) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) →
      Frames (gramC (gramN D i hi) (embT D)) → ℂ) (R : MvPolynomial _ ℂ),
      k ∈ AdForms (Tf.cls i hi).lev (embT D) (lamT u i) →
      k x = fnOf (gramC (gramN D i hi) (embT D)) (shiftOf (lamT u i)) (fun τ => (o.1 τ)⁻¹) R →
      (fun z => k x' ((Tf.val i hi).eY z)) = ((Tf.cls i hi).lev.chi κ : ℂ) • fun z =>
        fnOf (gramC (gramN D i hi) (embT D)) (shiftOf (lamT u i))
          (fun τ => ((frameTranslate (embT D) (embedding_conj_compat D) γ hγ o).1 τ)⁻¹) R ((Tf.val i hi).eY z) := by
    intro k R hk hkR
    funext z
    rw [Pi.smul_apply, smul_eq_mul,
      adelic_value_translate _ (embT D) (embedding_conj_compat D) (Submodule.mem_inf.1 hk).1 γ hγ x x' κ hx, hkR,
      Formalism.L2.Col.fnOf_tr (shiftOf (lamT u i)) _ _ R _ _ (fun τ => rfl)]
    simp only [hinv]
  rw [key g P0 hg eP, key h Q0 hh eQ, sesquilinear_smul_smul, (Tf.val i hi).ipV c _ (frame_translate_is_orthonormal _ _ γ hγ o ho) P0 hP0 Q0 hQ0]
  have e2 : (fun z => g x ((Tf.val i hi).eY z)) = fun z =>
      fnOf (gramC (gramN D i hi) (embT D)) (shiftOf (lamT u i)) (fun τ => (o.1 τ)⁻¹) P0 ((Tf.val i hi).eY z) := by
    rw [eP]
  have e3 : (fun z => h x ((Tf.val i hi).eY z)) = fun z =>
      fnOf (gramC (gramN D i hi) (embT D)) (shiftOf (lamT u i)) (fun τ => (o.1 τ)⁻¹) Q0 ((Tf.val i hi).eY z) := by
    rw [eQ]
  rw [e2, e3, (Tf.val i hi).ipV c' o ho P0 hP0 Q0 hQ0, Complex.conj_mul', (Tf.glev i hi).chi_unit κ]
  simp
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
