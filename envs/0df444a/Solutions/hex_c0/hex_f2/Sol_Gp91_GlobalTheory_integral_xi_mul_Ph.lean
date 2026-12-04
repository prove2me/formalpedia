-- Prove2me | solution 1 for Gp91.GlobalTheory.integral_xi_mul_Ph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:44:35.709747+00:00
-- url     : https://prove2.me/submissions/3c58e2aa-98f2-438c-931d-c688c97e1999

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_6a.hex_ba.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselFormalDegreeIdentityStatement
import Definitions.hex_ad.hex_69.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BesselSubgroupParameterMeasurePreservingImports
import Definitions.hex_68.hex_01.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_BesselCharacterUnipotentRadicalPropertiesImports
import Definitions.hex_7e.hex_33.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_IsHaarOnIffGroupsUnitaryUnipotentImports
import Definitions.hex_c2.hex_ad.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_32.hex_c4.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_BesselFormalDegreePairing
import Theorems.hex_9d.hex_5a.Thm_Gp91_GlobalTheory_besPhInt_bilin
import Theorems.hex_c3.hex_a4.Thm_Gp91_GlobalTheory_besPhInt_rank
import Theorems.hex_46.hex_fd.Thm_Gp91_GlobalTheory_besPhInt_xi
import Theorems.hex_d3.hex_85.Thm_Gp91_GlobalTheory_besPhInt_xi_cont
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f7.hex_72.Thm_GlobalTheory_T_besselCharacter_unipotentRadical_properties
import Theorems.hex_e7.hex_c5.Thm_GlobalTheory_T_besselSubgroup_parameter_measurePreserving
import Theorems.hex_c0.hex_a1.Thm_GlobalTheory_T_isHaarOn_iff_groups_unitary_unipotent
import Theorems.hex_87.hex_60.Thm_Gp91_GlobalTheory_T_bessel_formal_degree_identity
import Theorems.hex_d1.hex_60.Thm_Gp91_GlobalTheory_rep_basic_of_isDS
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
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


section
namespace GlobalTheory
end GlobalTheory
open GlobalTheory
namespace Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory
private theorem hsInner_smul_lemma_2 {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] (c : ℂ) (A C : Wq →L[ℂ] Wp) :
    B.hsInner (c • A) C = c * B.hsInner A C := by
  unfold Formalism.FourierDecayAlt.B.hsInner
  rw [← inner_smul_right]
  congr 1
private theorem isUnit_det_of_mem_UH_Hpk_of_inv_mem {k r : ℕ} (hk : 1 ≤ k)
    {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : g ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) (hg' : g⁻¹ ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r)) :
    IsUnit g.det := by
  by_contra hu
  rw [Matrix.nonsing_inv_apply_not_isUnit g hu] at hg'
  have h0 : Formalism.QuantumDeterminants.Hpk k r = 0 := by
    have h1 := hg'
    simp only [Formalism.QuantumDeterminants.UH, Set.mem_setOf_eq, Matrix.conjTranspose_zero, Matrix.zero_mul] at h1
    exact h1.symm
  have hr : r < 2 * r + k + 1 := by omega
  have hk0 : k ≠ 0 := by omega
  have h2 := congrFun (congrFun h0 ⟨r, hr⟩) ⟨r, hr⟩
  simp [Formalism.QuantumDeterminants.Hpk, hk0] at h2
private theorem integrable_and_integral_prod_bilin_eq_apply_integrals {α β E F G : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]
    (T : E →L[ℂ] F →L[ℂ] G) {u : α → E} {v : β → F} (hu : Integrable u μ) (hv : Integrable v ν) :
    Integrable (fun p : α × β => T (u p.1) (v p.2)) (μ.prod ν) ∧
      ∫ p, T (u p.1) (v p.2) ∂(μ.prod ν) = T (∫ a, u a ∂μ) (∫ b, v b ∂ν) := by
  have hint : Integrable (fun p : α × β => T (u p.1) (v p.2)) (μ.prod ν) := by
    refine Integrable.mono' ((MeasureTheory.Integrable.mul_prod hu.norm hv.norm).const_mul ‖T‖) ?_ ?_
    · exact T.continuous₂.comp_aestronglyMeasurable₂ hu.aestronglyMeasurable.comp_fst
        hv.aestronglyMeasurable.comp_snd
    · exact Filter.Eventually.of_forall (fun p => by
        have h1 := T.le_opNorm₂ (u p.1) (v p.2)
        simpa [mul_assoc] using h1)
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  have h1 : ∀ a, ∫ b, T (u a) (v b) ∂ν = T (u a) (∫ b, v b ∂ν) :=
    fun a => (T (u a)).integral_comp_comm hv
  simp_rw [h1]
  have h2 := (T.flip (∫ b, v b ∂ν)).integral_comp_comm hu
  simpa using h2
end GlobalTheory
end Gp91
end

set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory
namespace Gp91.GlobalTheory
theorem _root_.solution : HypsG → ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (mu : Fin (2 * r + k + 1) → ℝ) (h : ℝ) (R : Rep k r) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp] (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [CompleteSpace Wq] [FiniteDimensional ℂ Wq] (D : B.RealPlaceData k r Wp Wq) (l : R.H → Wp) (l' : R.H → Wq) (dd : ℝ), R.IsDG ε mu → Formalism.QuantumDeterminants.GapAtLeast ε mu h → GapOK k r h → IsBeL R D.z D.π D.μW D.μN l → IsBeL R D.z' D.π' D.μW' D.μN l' → (∀ w, w ≠ 0 → PI.BesselPeriodGGP.fdegH D.μG R.σ w = dd) → ∀ x ∈ R.TK, ∀ y ∈ R.TK, ∀ x' ∈ R.TK, ∀ y' ∈ R.TK, ∀ X X' : Wq →L[ℂ] Wp, Integrable (B.Ph D (fun g => ⟪x, R.σ g y⟫_ℂ • X) (fun g => ⟪x', R.σ g y'⟫_ℂ • X')) D.μSS ∧ ∫ p, B.xiTau D (1, 1) p * B.Ph D (fun g => ⟪x, R.σ g y⟫_ℂ • X) (fun g => ⟪x', R.σ g y'⟫_ℂ • X') p ∂D.μSS = ⟪l x, X (l' y)⟫_ℂ * star ⟪l x', X' (l' y')⟫_ℂ / (dd : ℂ) := by
  intro hH k r ε mu h R Wp _ _ _ _ Wq _ _ _ _ D l l' dd hDG _ _ hl hl' hdd x hx y hy x' hx' y' hy' X X'
  classical
  have hrep := rep_basic_of_isDS hH.1.2.2.1 k r ε mu R hDG
  have hmul := hrep.1
  have hone := hrep.2.1
  have hunit := hrep.2.2.1
  have hTKsm := hrep.2.2.2.2.1
  have hWpi : PI.BesselPeriodGGP.IsHaarOn (Formalism.QuantumDeterminants.UWset k r D.z) D.μW :=
    ((_root_.GlobalTheory.T.isHaarOn_iff_groups_unitary_unipotent k r D.μW).2.2 D.z D.z_mem D.T_pos D.k_pos).2 D.haarW
  have hNpi : PI.BesselPeriodGGP.IsHaarOn (Formalism.QuantumDeterminants.Nset k r) D.μN :=
    (_root_.GlobalTheory.T.isHaarOn_iff_groups_unitary_unipotent k r D.μN).2.1.2 D.haarN
  have hW'pi : PI.BesselPeriodGGP.IsHaarOn (Formalism.QuantumDeterminants.UWset k r D.z') D.μW' :=
    ((_root_.GlobalTheory.T.isHaarOn_iff_groups_unitary_unipotent k r D.μW').2.2 D.z' D.z'_mem D.T'_pos D.k_pos).2 D.haarW'
  haveI : SigmaFinite D.μW := hWpi.1
  haveI : SigmaFinite D.μN := hNpi.1
  haveI : SigmaFinite D.μW' := hW'pi.1
  have h55 := _root_.GlobalTheory.T.besselSubgroup_parameter_measurePreserving k r D.z D.μW D.μN D.k_pos D.z_mem D.T_pos hWpi hNpi
  have h55' := _root_.GlobalTheory.T.besselSubgroup_parameter_measurePreserving k r D.z' D.μW' D.μN D.k_pos D.z'_mem D.T'_pos hW'pi hNpi
  have h54 := _root_.GlobalTheory.T.besselCharacter_unipotentRadical_properties k r D.z Formalism.QuantumDeterminants.cStd D.z_mem
  have h54' := _root_.GlobalTheory.T.besselCharacter_unipotentRadical_properties k r D.z' Formalism.QuantumDeterminants.cStd D.z'_mem
  obtain ⟨Φ, hΦ, hΦd⟩ : ∃ Φ : Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r → Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r,
      MeasurePreserving Φ (D.μW.prod D.μN) (D.μW.prod D.μN) ∧
        ∀ q, Φ q = ((fun i j => (Matrix.of q.1)⁻¹ i j), (fun i j => (Matrix.of q.2)⁻¹ i j)) :=
    ⟨_, h55.2.2.2.2.1, fun q => rfl⟩
  obtain ⟨Ψ, hΨ, hΨd⟩ : ∃ Ψ : Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r → Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r,
      MeasurePreserving Ψ (D.μW'.prod D.μN) (D.μW'.prod D.μN) ∧
        ∀ q, Ψ q = ((fun i j => Matrix.of q.1 i j),
          (fun i j => ((Matrix.of q.1)⁻¹ * Matrix.of q.2 * Matrix.of q.1) i j)) :=
    ⟨_, h55'.2.2.2.1, fun q => rfl⟩
  obtain ⟨U, hUd⟩ : ∃ U : Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r → Wp →L[ℂ] Wp, ∀ q, U q =
      (Formalism.QuantumDeterminants.psi k r D.z Formalism.QuantumDeterminants.cStd (Matrix.of q.2) *
        ⟪(R.σ (Matrix.of q.2 * Matrix.of q.1)) x, x'⟫_ℂ) • D.π (Matrix.of q.1) := ⟨_, fun q => rfl⟩
  obtain ⟨V, hVd⟩ : ∃ V : Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r → Wq →L[ℂ] Wq, ∀ q, V q =
      (star (Formalism.QuantumDeterminants.psi k r D.z' Formalism.QuantumDeterminants.cStd (Matrix.of q.2)) *
        ⟪y', (R.σ (Matrix.of q.2 * Matrix.of q.1)) y⟫_ℂ) • D.π' (Matrix.of q.1)⁻¹ := ⟨_, fun q => rfl⟩
  have hUeq : ∀ q : Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r, Matrix.of q.1 ∈ Formalism.QuantumDeterminants.UWset k r D.z →
      Matrix.of q.2 ∈ Formalism.QuantumDeterminants.Nset k r →
      Formalism.FourierDecayAlt.ThreeDimData.beInt D.z Formalism.QuantumDeterminants.cStd D.π R.σ x' x (Φ q) = U q := by
    intro q hH hN
    obtain ⟨hNinv, hψinv⟩ := h54.2.2.1 _ hN
    have hHinv := (h54.2.2.2.2.1 _ hH _ hH).2.1
    have hHG := (h54.2.2.2.2.1 _ hH _ hH).2.2
    have hHinvG := (h54.2.2.2.2.1 _ hHinv _ hHinv).2.2
    have hNG := h54.2.2.2.2.2 _ hN
    have hNinvG := h54.2.2.2.2.2 _ hNinv
    have huH := isUnit_det_of_mem_UH_Hpk_of_inv_mem D.k_pos hH.1 hHinv.1
    have huN := isUnit_det_of_mem_UH_Hpk_of_inv_mem D.k_pos hN.1 hNinv.1
    have hin : ⟪x, (R.σ ((Matrix.of q.1)⁻¹ * (Matrix.of q.2)⁻¹)) x'⟫_ℂ =
        ⟪(R.σ (Matrix.of q.2 * Matrix.of q.1)) x, x'⟫_ℂ := by
      rw [hmul _ hNG _ hHG, hmul _ hHinvG _ hNinvG]
      calc ⟪x, (R.σ (Matrix.of q.1)⁻¹) ((R.σ (Matrix.of q.2)⁻¹) x')⟫_ℂ
          = ⟪(R.σ (Matrix.of q.1)) x,
              (R.σ (Matrix.of q.1)) ((R.σ (Matrix.of q.1)⁻¹) ((R.σ (Matrix.of q.2)⁻¹) x'))⟫_ℂ :=
            (hunit _ hHG _ _).symm
        _ = ⟪(R.σ (Matrix.of q.1)) x, (R.σ (Matrix.of q.2)⁻¹) x'⟫_ℂ := by
            rw [← hmul _ hHG _ hHinvG, Matrix.mul_nonsing_inv _ huH, hone]
        _ = ⟪(R.σ (Matrix.of q.2)) ((R.σ (Matrix.of q.1)) x),
              (R.σ (Matrix.of q.2)) ((R.σ (Matrix.of q.2)⁻¹) x')⟫_ℂ :=
            (hunit _ hNG _ _).symm
        _ = ⟪(R.σ (Matrix.of q.2)) ((R.σ (Matrix.of q.1)) x), x'⟫_ℂ := by
            rw [← hmul _ hNG _ hNinvG, Matrix.mul_nonsing_inv _ huN, hone]
    rw [hΦd, hUd]
    show (⟪x, (R.σ ((Matrix.of q.1)⁻¹ * (Matrix.of q.2)⁻¹)) x'⟫_ℂ *
        star (Formalism.QuantumDeterminants.psi k r D.z Formalism.QuantumDeterminants.cStd (Matrix.of q.2)⁻¹)) • D.π ((Matrix.of q.1)⁻¹)⁻¹ = _
    rw [hψinv, star_star, Matrix.nonsing_inv_nonsing_inv _ huH, hin]
    congr 1
    ring
  have hVeq : ∀ q : Formalism.QuantumDeterminants.Mt k r × Formalism.QuantumDeterminants.Mt k r, Matrix.of q.1 ∈ Formalism.QuantumDeterminants.UWset k r D.z' →
      Matrix.of q.2 ∈ Formalism.QuantumDeterminants.Nset k r →
      Formalism.FourierDecayAlt.ThreeDimData.beInt D.z' Formalism.QuantumDeterminants.cStd D.π' R.σ y y' (Ψ q) = V q := by
    intro q hH hN
    have hHinv := (h54'.2.2.2.2.1 _ hH _ hH).2.1
    have huH := isUnit_det_of_mem_UH_Hpk_of_inv_mem D.k_pos hH.1 hHinv.1
    have hψc := (h54'.2.2.2.1 _ hH _ hN).2.2.2
    have hm : Matrix.of q.1 * ((Matrix.of q.1)⁻¹ * Matrix.of q.2 * Matrix.of q.1) =
        Matrix.of q.2 * Matrix.of q.1 := by
      rw [← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv _ huH, one_mul]
    rw [hΨd, hVd]
    show (⟪y', (R.σ (Matrix.of q.1 * ((Matrix.of q.1)⁻¹ * Matrix.of q.2 * Matrix.of q.1))) y⟫_ℂ *
        star (Formalism.QuantumDeterminants.psi k r D.z' Formalism.QuantumDeterminants.cStd ((Matrix.of q.1)⁻¹ * Matrix.of q.2 * Matrix.of q.1))) •
        D.π' (Matrix.of q.1)⁻¹ = _
    rw [hm, hψc]
    congr 1
    ring
  have hbe := hl.2 x' (hTKsm x' hx') x hx
  have hbe' := hl'.2 y (hTKsm y hy) y' hy'
  have hUi : Integrable U (D.μW.prod D.μN) ∧
      ∫ q, U q ∂(D.μW.prod D.μN) = (innerSL ℂ (l x)).smulRight (l x') := by
    have hcomp : (fun q => Formalism.FourierDecayAlt.ThreeDimData.beInt D.z Formalism.QuantumDeterminants.cStd D.π R.σ x' x (Φ q))
        =ᵐ[D.μW.prod D.μN] U :=
      h55.2.2.2.2.2.mono (fun q hq => hUeq q hq.1 hq.2)
    have hint1 : Integrable (fun q => Formalism.FourierDecayAlt.ThreeDimData.beInt D.z Formalism.QuantumDeterminants.cStd D.π R.σ x' x (Φ q))
        (D.μW.prod D.μN) :=
      (hΦ.integrable_comp hbe.1.aestronglyMeasurable).mpr hbe.1
    refine ⟨hint1.congr hcomp, ?_⟩
    rw [← integral_congr_ae hcomp, ← integral_map hΦ.measurable.aemeasurable
      (by rw [hΦ.map_eq]; exact hbe.1.aestronglyMeasurable), hΦ.map_eq]
    exact hbe.2
  have hVi : Integrable V (D.μW'.prod D.μN) ∧
      ∫ q, V q ∂(D.μW'.prod D.μN) = (innerSL ℂ (l' y')).smulRight (l' y) := by
    have hcomp : (fun q => Formalism.FourierDecayAlt.ThreeDimData.beInt D.z' Formalism.QuantumDeterminants.cStd D.π' R.σ y y' (Ψ q))
        =ᵐ[D.μW'.prod D.μN] V :=
      h55'.2.2.2.2.2.mono (fun q hq => hVeq q hq.1 hq.2)
    have hint1 : Integrable (fun q => Formalism.FourierDecayAlt.ThreeDimData.beInt D.z' Formalism.QuantumDeterminants.cStd D.π' R.σ y y' (Ψ q))
        (D.μW'.prod D.μN) :=
      (hΨ.integrable_comp hbe'.1.aestronglyMeasurable).mpr hbe'.1
    refine ⟨hint1.congr hcomp, ?_⟩
    rw [← integral_congr_ae hcomp, ← integral_map hΨ.measurable.aemeasurable
      (by rw [hΨ.map_eq]; exact hbe'.1.aestronglyMeasurable), hΨ.map_eq]
    exact hbe'.2
  have haeSS : ∀ᵐ p ∂((D.μW.prod D.μN).prod (D.μW'.prod D.μN)), D.inSS p := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := D.μW.prod D.μN)
      (ν := D.μW'.prod D.μN)).ae h55.2.2.2.2.2
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := D.μW.prod D.μN)
      (ν := D.μW'.prod D.μN)).ae h55'.2.2.2.2.2
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨hp1.1, hp1.2, hp2.1, hp2.2⟩
  obtain ⟨T, hT⟩ := besPhInt_bilin X X'
  have hFub := integrable_and_integral_prod_bilin_eq_apply_integrals T hUi.1 hVi.1
  have hpt : ∀ p : B.SS k r, D.inSS p →
      B.xiTau D (1, 1) p * B.Ph D (fun g => ⟪x, R.σ g y⟫_ℂ • X) (fun g => ⟪x', R.σ g y'⟫_ℂ • X') p =
        (1 / (dd : ℂ)) * T (U p.1) (V p.2) := by
    intro p hp
    rw [(Gp91.GlobalTheory.T.bessel_formal_degree_identity hH k r ε mu R Wp Wq D dd hDG hdd x y x' y' X X' p hp).2, besPhInt_xi, hT,
      hUd, hVd, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, hsInner_smul_lemma_2, hsInner_smul_lemma_2]
    simp only [Formalism.FourierDecayAlt.JF.sL, Formalism.FourierDecayAlt.JF.sR]
    ring
  have hae : (fun p => B.xiTau D (1, 1) p *
      B.Ph D (fun g => ⟪x, R.σ g y⟫_ℂ • X) (fun g => ⟪x', R.σ g y'⟫_ℂ • X') p)
      =ᵐ[D.μSS] fun p => (1 / (dd : ℂ)) * T (U p.1) (V p.2) :=
    haeSS.mono (fun p hp => hpt p hp)
  have hF1 : Integrable (fun p => T (U p.1) (V p.2)) D.μSS := hFub.1
  have hF2 : ∫ p, T (U p.1) (V p.2) ∂D.μSS =
      T (∫ q, U q ∂(D.μW.prod D.μN)) (∫ q, V q ∂(D.μW'.prod D.μN)) := hFub.2
  have hint2 : Integrable (fun p => B.xiTau D (1, 1) p *
      B.Ph D (fun g => ⟪x, R.σ g y⟫_ℂ • X) (fun g => ⟪x', R.σ g y'⟫_ℂ • X') p) D.μSS :=
    (hF1.const_mul (1 / (dd : ℂ))).congr hae.symm
  have hxi := besPhInt_xi_cont D
  have hnorm : ∀ p, ‖B.xiTau D (1, 1) p‖ = 1 := by
    intro p
    unfold Formalism.FourierDecayAlt.B.xiTau
    exact Complex.norm_exp_I_mul_ofReal _
  refine ⟨?_, ?_⟩
  · have hint3 : Integrable (fun p => star (B.xiTau D (1, 1) p) * (B.xiTau D (1, 1) p *
        B.Ph D (fun g => ⟪x, R.σ g y⟫_ℂ • X) (fun g => ⟪x', R.σ g y'⟫_ℂ • X') p)) D.μSS :=
      hint2.congr' ((hxi.star.aestronglyMeasurable).mul hint2.aestronglyMeasurable)
        (Filter.Eventually.of_forall (fun p => by simp [hnorm]))
    refine hint3.congr (Filter.Eventually.of_forall (fun p => ?_))
    beta_reduce
    rw [← mul_assoc, Complex.star_def, Complex.conj_mul', hnorm]
    simp
  · rw [integral_congr_ae hae, integral_const_mul, hF2, hUi.2, hVi.2, hT,
      besPhInt_rank X X' (l x) (l x') (l' y) (l' y')]
    ring
end Gp91.GlobalTheory
