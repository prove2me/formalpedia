-- Prove2me | solution 2 for GlobalTheory.UnramAdm.unr_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:41:45.629482+00:00
-- url     : https://prove2.me/submissions/74655d3a-5c36-400b-b104-3633856a5c4e

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZl
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_8c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientOfFullRepresentation
import Theorems.hex_2b.hex_41.Thm_GlobalTheory_UnramAdm_admissible_crystallineCharacterQuotient
import Theorems.hex_3e.hex_a2.Thm_GlobalTheory_UnramAdm_ext_mem
import Theorems.hex_29.hex_2b.Thm_GlobalTheory_UnramAdm_exists_mu
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_9b.Thm_GlobalTheory_AdmClasses_exists_pow_smul_eq_zero
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_AdmLoc_SameSS_trans
import Theorems.hex_03.hex_76.Thm_GlobalTheory_AdmLoc_twist_twCoef
import Theorems.hex_a4.hex_60.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AdmissibleCharUnramified_cocycle_add
import Theorems.hex_2a.hex_6b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AdmissibleCharUnramified_twCoef_chi_one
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



set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct Pointwise
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1 H2)
noncomputable section
open GlobalTheory GlobalTheory.UnramAdm
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} (emb : ZMod n → (K₀ →ₐ[Qp] LL))
    (Γ : GalData G Qp LL O) [Algebra ℤ_[l] O]
namespace GlobalTheory.UnramAdm
theorem _root_.solution (hR : IsTopologicalRing LL) (hO : IsDomain O) (hD : IsDiscreteValuationRing O)
    (hFr : IsFractionRing O LL) (hch : CharZero O) (hu : ¬ IsUnit ((l : ℕ) : O))
    (hfin : ∀ m : ℕ, Finite (O ⧸ Ideal.span {((l : ℕ) : O) ^ m}))
    (hcont : Continuous fun x : ℤ_[l] => algebraMap O LL (algebraMap ℤ_[l] O x)) (I : Subgroup G)
    (hgen : ∃ (F : G) (ν : G →* Multiplicative ℤ_[l]), Continuous ν ∧ (∀ σ ∈ I, ν σ = 1) ∧
      ν F = Multiplicative.ofAdd 1 ∧ (Subgroup.closure (insert F (I : Set G))).topologicalClosure = ⊤)
    {r : ℕ} (D : TopData n r) (hl : Irreducible Γ.lam) (hG : IsTopGal PD emb D Γ)
    (hsum : ∀ (T T' T'' : LocLat G Qp LL O) (U U' : ZMod n → Multiset ℤ) (e : T''.V ≃ₗ[LL] (T.V × T'.V)),
      (∀ σ x, e (T''.ρ σ x) = (T.ρ σ (e x).1, T'.ρ σ (e x).2)) → CrysWith PD emb T.ρ U →
      CrysWith PD emb T'.ρ U' → CrysWith PD emb T''.ρ (fun i => U i + U' i))
    (htw : ∀ (T : LocLat G Qp LL O) (U : ZMod n → Multiset ℤ) (θ : G →* Oˣ) (a : ZMod n → ℤ),
      CrysWith PD emb T.ρ U → IsCrysChar PD emb θ a →
      CrysWith PD emb (twistRep T.ρ (chiLL LL θ)) (fun i => (U i).map (· + a i)) ∧
      IsCrysChar PD emb θ⁻¹ (fun i => -a i))
    (hε : IsCrysChar PD emb Γ.ε (fun _ => -1))
    (hun : ∀ μ : G →* Oˣ, (Continuous fun σ => algebraMap O LL (μ σ)) → (∀ σ ∈ I, μ σ = 1) →
      IsCrysChar PD emb μ (fun _ => 0))
    (hcl : GlobalTheory.AdmClasses.ClosedClass (fun (N : Type) [AddCommGroup N] [Module O N] (π : Representation O G N) =>
      Admissible PD emb Γ D.t D.Ut π))
    (X : Type) [AddCommGroup X] [Module O X] [Finite X] (hX : Admissible PD emb Γ D.t D.Ut (coefRep (Γ.Wchi 1) X)) :
    GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified.homModInertia Γ X I ⊆ adm PD emb Γ D.t D.Ut (Γ.Wchi 1) X := by
  rintro _ ⟨z, rfl, hz⟩
  obtain ⟨a, ha1, ha⟩ := GlobalTheory.AdmClasses.exists_pow_smul_eq_zero hl X
  have hp : Γ.lam ∣ ((l : ℕ) : O) := by
    rw [← Ideal.mem_span_singleton, ← hl.maximalIdeal_eq]
    exact hu
  have hpa := pow_dvd_pow_of_dvd hp a
  have h0 : ((l : ℕ) : O) ^ a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
  have hM : ∀ m : O ⊗[O] X, ((l : ℕ) : O) ^ a • m = 0 := by
    intro m
    obtain ⟨d, hd⟩ := hpa
    rw [hd, mul_smul, smul_tensor_eq_zero ha]
  obtain ⟨F, ν, hν, hI, hF, hG'⟩ := hgen
  obtain ⟨μ, w, hμ, hμI, hw, hzw⟩ := exists_mu I F ν hν hI hF hG' a ha1 hcont hM _ z.2.1.1
    (GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified.cocycle_add Γ X z) hz
  have hf : Finite (O ⧸ Ideal.span {(((l : ℕ) : O) ^ a) ^ 2}) := by
    rw [← pow_mul]; exact hfin _
  have key : ∀ μ : G →* Oˣ, (Continuous fun g => algebraMap O LL (μ g)) → (∀ σ ∈ I, μ σ = 1) →
      (∀ g, Γ.lam ∣ (μ g : O) - 1) →
      Admissible PD emb Γ D.t D.Ut (scalRep (O ⧸ Ideal.span {(((l : ℕ) : O) ^ a) ^ 2}) (Γ.χ₁ * μ)) :=
    fun μ h1 h2 h3 => admissible_crystallineCharacterQuotient PD emb Γ D hl hG hsum htw hε μ (hun μ h1 h2) h3 (pow_ne_zero 2 h0)
  refine ⟨a, ha, ha1, z, rfl, ?_⟩
  refine ext_mem hcl _ (GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified.twCoef_chi_one Γ X) _ hpa h0 z _ μ w
    hw _ hzw ?_ (key 1 (continuous_const (y := algebraMap O LL 1)) (fun _ _ => rfl) fun g => ⟨0, by simp⟩) (key μ hμ hμI fun g => ?_)
  · rw [twist_twCoef]
    exact hX
  · rw [hw, add_sub_cancel_left]
    exact ((dvd_pow_self _ (by omega)).trans hpa).mul_right _
end GlobalTheory.UnramAdm
