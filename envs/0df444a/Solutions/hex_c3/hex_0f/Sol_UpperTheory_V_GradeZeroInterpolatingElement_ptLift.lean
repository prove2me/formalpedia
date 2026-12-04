-- Prove2me | solution 1 for UpperTheory.V.GradeZeroInterpolatingElement.ptLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:58:26.129983+00:00
-- url     : https://prove2.me/submissions/e525015f-12d3-4259-8ed2-89d3797c4593

import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_f7.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_WcompMulHomog
import Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SInternal
import Definitions.hex_ad.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_PtLift
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_MemLoc_InvCris_mem_range
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ca.hex_5a.Thm_UpperTheory_V_GradeZeroInterpolatingElement_kerA
import Theorems.hex_46.hex_83.Thm_UpperTheory_V_GradeZeroInterpolatingElement_sInternal
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
private theorem pt_of_ft {K C : Type} [Field K] [IsAlgClosed K] [CommRing C] [Algebra K C] [Nontrivial C]
    [Algebra.FiniteType K C] : Nonempty (C →ₐ[K] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal C
  letI : Field (C ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType K (C ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m) (Ideal.Quotient.mkₐ_surjective K m)
  haveI : Module.Finite K (C ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (C ⧸ m)
  haveI : Algebra.IsIntegral K (C ⧸ m) := Algebra.IsIntegral.of_finite K _
  have hb : Function.Bijective (algebraMap K (C ⧸ m)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨((AlgEquiv.ofBijective (Algebra.ofId K (C ⧸ m)) hb).symm : (C ⧸ m) →ₐ[K] K).comp
    (Ideal.Quotient.mkₐ K m)⟩
private theorem pt_of_lin {A B K : Type} [CommRing A] [CommRing B] [Field K] [IsAlgClosed K] [Algebra A B]
    [Algebra A K] [Algebra.FiniteType A B] (ρ : B →ₗ[A] K) (h : ρ 1 = 1) : Nonempty (B →ₐ[A] K) := by
  classical
  let f : TensorProduct A K B →ₗ[A] K := TensorProduct.lift ((LinearMap.mul A K).compl₂ ρ)
  have hf : f 1 = 1 := by
    rw [Algebra.TensorProduct.one_def]
    simp [f, h]
  haveI : Nontrivial (TensorProduct A K B) := by
    refine ⟨⟨1, 0, fun h0 => ?_⟩⟩
    have h1 := congrArg f h0
    rw [hf, map_zero] at h1
    exact one_ne_zero h1
  haveI : Algebra.FiniteType K (TensorProduct A K B) := Algebra.FiniteType.baseChange K
  obtain ⟨φ⟩ := pt_of_ft (K := K) (C := TensorProduct A K B)
  exact ⟨(φ.restrictScalars A).comp Algebra.TensorProduct.includeRight⟩
private theorem ext_of_proj {O A B K : Type} [CommRing O] [CommRing A] [CommRing B] [Field K] [IsAlgClosed K]
    [Algebra O A] [Algebra O B] [Algebra O K] (φ : A →ₐ[O] B) (x : A →ₐ[O] K) (hk : ∀ f, φ f = 0 → x f = 0)
    (P : B →+ B) (hP : ∀ f s, P (φ f * s) = φ f * P s) (hr : ∀ s, ∃ f, φ f = P s) (h1 : P 1 = 1)
    (s : Set B) (hs : s.Finite) (hg : Algebra.adjoin O (Set.range φ ∪ s) = ⊤) :
    ∃ ξ : B →ₐ[O] K, ξ.comp φ = x := by
  classical
  letI : Algebra A B := φ.toRingHom.toAlgebra
  letI : Algebra A K := x.toRingHom.toAlgebra
  have hwd : ∀ f g, φ f = φ g → x f = x g := fun f g hfg => by
    have h0 := hk (f - g) (by rw [map_sub, hfg, sub_self])
    rwa [map_sub, sub_eq_zero] at h0
  choose pre hpre using hr
  have hO : ∀ r : O, algebraMap O B r = algebraMap A B (algebraMap O A r) := fun r => by
    show algebraMap O B r = φ (algebraMap O A r)
    rw [AlgHom.commutes]
  let ρ : B →ₗ[A] K :=
    { toFun := fun t => x (pre t)
      map_add' := fun t u => by
        rw [← map_add]
        apply hwd
        rw [map_add, hpre, hpre, hpre, map_add]
      map_smul' := fun a t => by
        show x (pre (a • t)) = x a * x (pre t)
        rw [← map_mul]
        apply hwd
        rw [hpre, map_mul, hpre, Algebra.smul_def]
        exact hP a t }
  have h1' : ρ 1 = 1 := by
    show x (pre 1) = 1
    rw [← map_one x]
    apply hwd
    rw [hpre, h1, map_one]
  haveI : Algebra.FiniteType A B := by
    refine ⟨⟨hs.toFinset, ?_⟩⟩
    rw [eq_top_iff]
    rintro b -
    have hb : b ∈ Algebra.adjoin O (Set.range φ ∪ s) := by
      rw [hg]
      trivial
    rw [Set.Finite.coe_toFinset]
    induction hb using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ⟨f, rfl⟩ | hy
      · exact Subalgebra.algebraMap_mem _ f
      · exact Algebra.subset_adjoin hy
    | algebraMap r =>
      rw [hO]
      exact Subalgebra.algebraMap_mem _ _
    | add y z _ _ hy hz => exact add_mem hy hz
    | mul y z _ _ hy hz => exact mul_mem hy hz
  obtain ⟨ψ⟩ := pt_of_lin ρ h1'
  refine ⟨{ toRingHom := ψ.toRingHom, commutes' := fun r => ?_ }, ?_⟩
  · show ψ (algebraMap O B r) = algebraMap O K r
    rw [hO, ψ.commutes]
    exact x.commutes r
  · ext f
    exact ψ.commutes f
private theorem exists_proj {O S X : Type} [CommRing O] [AddCommGroup S] [Module O S] (𝒜 : X → Submodule O S)
    (h : iSupIndep 𝒜) (p : X → Prop) [DecidablePred p] :
    ∃ P : S → S, P 0 = 0 ∧ (∀ a ∈ ⨆ j, 𝒜 j, ∀ b ∈ ⨆ j, 𝒜 j, P (a + b) = P a + P b) ∧
      ∀ j, ∀ a ∈ 𝒜 j, P a = if p j then a else 0 := by
  classical
  let L := DFinsupp.lsum ℕ (fun i => (𝒜 i).subtype)
  let Q := DFinsupp.lsum ℕ (fun i => if p i then (𝒜 i).subtype else (0 : 𝒜 i →ₗ[O] S))
  have hL : Function.Injective L := h.dfinsupp_lsum_injective
  let P : S → S := fun t => if ht : ∃ y, L y = t then Q ht.choose else 0
  have hP : ∀ y, P (L y) = Q y := fun y => by
    have ht : ∃ y', L y' = L y := ⟨y, rfl⟩
    show (if ht : ∃ y', L y' = L y then Q ht.choose else 0) = Q y
    rw [dif_pos ht, hL ht.choose_spec]
  have hmem : ∀ a ∈ ⨆ j, 𝒜 j, ∃ y, L y = a := fun a ha => by
    rw [Submodule.iSup_eq_range_dfinsupp_lsum] at ha
    exact LinearMap.mem_range.1 ha
  refine ⟨P, ?_, ?_, ?_⟩
  · have h0 := hP 0
    rwa [map_zero, map_zero] at h0
  · intro a ha b hb
    obtain ⟨ya, rfl⟩ := hmem a ha
    obtain ⟨yb, rfl⟩ := hmem b hb
    rw [← map_add, hP, hP, hP, map_add]
  · intro j a ha
    have e : L (DFinsupp.single j ⟨a, ha⟩) = a := by
      simp [L]
    conv_lhs => rw [← e]
    rw [hP]
    simp only [Q, DFinsupp.lsum_single]
    split_ifs <;> simp
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.GradeZeroInterpolatingElement
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ M : Model D, ∀ x : M.A →ₐ[c.O] PadicAlgCl l, OnS M.eqns.ideal x → ∃ ξ : M.SS →ₐ[c.O] PadicAlgCl l, ξ.comp M.toSS = x := by
  intro Ω _ _ _ l _ c D hD M x hx
  obtain ⟨hind, ⟨s, hs1, hs2⟩, -⟩ := sInternal D hD M
  obtain ⟨hk1, hk2, -⟩ := kerA D hD M
  obtain ⟨P, hP0, hPadd, hPj⟩ := exists_proj M.sPart hind (fun j : ℤ × ℤ => j.1 = 0)
  have hz0 : ((M.toSS 0 : M.SS) : M.S) = 0 := by
    have e0 : M.toSS 0 = 0 := M.toSS.map_zero
    rw [e0]
    rfl
  have hPS : ∀ y ∈ ⨆ j, M.sPart j, P y ∈ ⨆ j, M.sPart j ∧ ∃ f : M.A, (M.toSS f : M.S) = P y := by
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem j y hy =>
      rw [hPj j y hy]
      split_ifs with hj
      · refine ⟨Submodule.mem_iSup_of_mem j hy, ?_⟩
        obtain ⟨j1, j2⟩ := j
        simp only at hj
        subst hj
        obtain ⟨f, -, hf⟩ := hk2 j2 ⟨y, M.sPart_le hy⟩ hy
        exact ⟨f, congrArg Subtype.val hf⟩
      · exact ⟨zero_mem _, 0, hz0⟩
    | zero =>
      rw [hP0]
      exact ⟨zero_mem _, 0, hz0⟩
    | add a b ha hb iha ihb =>
      rw [hPadd a ha b hb]
      obtain ⟨h1, f1, hf1⟩ := iha
      obtain ⟨h2, f2, hf2⟩ := ihb
      refine ⟨add_mem h1 h2, f1 + f2, ?_⟩
      have e : M.toSS (f1 + f2) = M.toSS f1 + M.toSS f2 := M.toSS.map_add f1 f2
      rw [← hf1, ← hf2, e]
      rfl
  have hπm : ∀ g ∈ ⨆ n, M.aPart n, ∀ y ∈ ⨆ j, M.sPart j, M.π g * y ∈ ⨆ j, M.sPart j :=
    fun g hg y hy => M.SS.mul_mem (M.π_mem ⟨g, hg⟩) hy
  have hPmul : ∀ g ∈ ⨆ n, M.aPart n, ∀ y ∈ ⨆ j, M.sPart j, P (M.π g * y) = M.π g * P y := by
    intro g hg
    induction hg using Submodule.iSup_induction' with
    | mem n g hg =>
      intro y hy
      have hg' : g ∈ ⨆ n, M.aPart n := Submodule.mem_iSup_of_mem n hg
      induction hy using Submodule.iSup_induction' with
      | mem j y hy =>
        have hπ : M.π g ∈ M.sPart (0, n) := Submodule.mem_map_of_mem (f := M.π.toLinearMap) hg
        have hgy : M.π g * y ∈ M.sPart ((0, n) + j) := SetLike.GradedMul.mul_mem hπ hy
        rw [hPj _ _ hgy, hPj _ _ hy]
        simp only [Prod.fst_add, zero_add]
        split_ifs <;> simp
      | zero => rw [mul_zero, hP0, mul_zero]
      | add a b ha hb iha ihb =>
        rw [mul_add, hPadd _ (hπm g hg' a ha) _ (hπm g hg' b hb), iha, ihb, hPadd a ha b hb, mul_add]
    | zero =>
      intro y hy
      have e0 : M.π 0 = 0 := M.π.map_zero
      rw [e0, zero_mul, hP0, zero_mul]
    | add g h hg hh ihg ihh =>
      intro y hy
      have e : M.π (g + h) = M.π g + M.π h := M.π.map_add g h
      rw [e, add_mul, hPadd _ (hπm g hg y hy) _ (hπm h hh y hy), ihg y hy, ihh y hy, add_mul]
  let P' : M.SS →+ M.SS :=
    { toFun := fun y => ⟨P y.1, (hPS y.1 y.2).1⟩
      map_zero' := Subtype.ext hP0
      map_add' := fun a b => Subtype.ext (hPadd _ a.2 _ b.2) }
  have h1P : P 1 = 1 := by
    have h1 := hPj 0 1 SetLike.GradedOne.one_mem
    simpa using h1
  let s' : Set M.SS := Subtype.val ⁻¹' (s : Set M.S)
  have hs' : s'.Finite := s.finite_toSet.preimage Subtype.val_injective.injOn
  have hgen : Algebra.adjoin c.O (Set.range M.toSS ∪ s') = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    have key : Algebra.adjoin c.O ((M.sPart 0 : Set M.S) ∪ (s : Set M.S)) ≤
        (Algebra.adjoin c.O (Set.range M.toSS ∪ s')).map M.SS.val := by
      apply Algebra.adjoin_le
      rintro z (hz | hz)
      · obtain ⟨f, -, hf⟩ := hk2 0 ⟨z, M.sPart_le hz⟩ hz
        exact Subalgebra.mem_map.2 ⟨⟨z, M.sPart_le hz⟩, Algebra.subset_adjoin (Or.inl ⟨f, hf⟩), rfl⟩
      · obtain ⟨w, hw⟩ := hs1 z hz
        exact Subalgebra.mem_map.2 ⟨⟨z, M.sPart_le hw⟩, Algebra.subset_adjoin (Or.inr hz), rfl⟩
    have hy : (y : M.S) ∈ Algebra.adjoin c.O ((M.sPart 0 : Set M.S) ∪ (s : Set M.S)) := by
      rw [hs2]
      exact y.2
    obtain ⟨z, hz, hzy⟩ := Subalgebra.mem_map.1 (key hy)
    have hzy' : z = y := Subtype.ext hzy
    rw [← hzy']
    exact hz
  exact ext_of_proj M.toSS x (fun f hf => hx f ((hk1 f).1 hf)) P'
    (fun f y => Subtype.ext (hPmul f.1 f.2 y.1 y.2))
    (fun y => ⟨(hPS y.1 y.2).2.choose, Subtype.ext (hPS y.1 y.2).2.choose_spec⟩)
    (Subtype.ext h1P) s' hs' hgen
end UpperTheory.V.GradeZeroInterpolatingElement
