-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.NotCompact.not_isCompact_planeSupp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:41:03.793497+00:00
-- url     : https://prove2.me/submissions/367d878d-3c0a-495d-815e-6ab0dbf64187

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_24.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftDetOneApproxPair
import Definitions.hex_7d.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorFieldOrSplitIdempotent
import Definitions.hex_3f.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLiftDetOneAdelicApprox
import Theorems.hex_8b.hex_4d.Thm_GlobalTheory_CompanionTheory_SaGen_NotCompact_hform_add_right
import Theorems.hex_70.hex_39.Thm_GlobalTheory_CompanionTheory_SaGen_NotCompact_hform_smul_right
import Theorems.hex_57.hex_17.Thm_GlobalTheory_CompanionTheory_SaGen_NotCompact_hform_add_left
import Theorems.hex_df.hex_03.Thm_GlobalTheory_CompanionTheory_SaGen_NotCompact_hform_smul_left
import Theorems.hex_be.hex_7d.Thm_GlobalTheory_CompanionTheory_SaGen_NotCompact_hform_conj
import Theorems.hex_9d.hex_ac.Thm_GlobalTheory_CompanionTheory_SaGen_NotCompact_phi_tmul
import Theorems.hex_ac.hex_4f.Thm_GlobalTheory_CompanionTheory_SaGen_NotCompact_continuous_phi_pB
import Theorems.hex_35.hex_61.Thm_GlobalTheory_CompanionTheory_SaGen_NotCompact_pB_lift
import Theorems.hex_fc.hex_2d.Thm_GlobalTheory_CompanionTheory_SaGen_NotCompact_lift_fixes
import Theorems.hex_b3.hex_ae.Thm_GlobalTheory_CompanionTheory_SaGen_NotCompact_exists_point
import Theorems.hex_7a.hex_ba.Thm_GlobalTheory_CompanionTheory_SaGen_NotCompact_sum_form
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_bf.hex_29.Thm_GlobalTheory_CompanionTheory_SaGen_Dichotomy_exists_theta
import Theorems.hex_81.hex_73.Thm_GlobalTheory_CompanionTheory_SaGen_Dichotomy_sigma_sigma
import Theorems.hex_8d.hex_fa.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_det_qr
import Theorems.hex_ea.hex_f6.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_hform_incV
import Theorems.hex_77.hex_97.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_iB_mul_one_tmul
import Theorems.hex_b4.hex_2d.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_qr_mulVec
import Theorems.hex_27.hex_45.Thm_GlobalTheory_CompanionTheory_SaGen_LiftPlane_sigR_incl
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NotCompact
open GlobalTheory.CompanionTheory.SaGen.LiftPlane (det_qr qr_mulVec iB_mul_one_tmul sigR_incl hform_incV)
namespace GlobalTheory.CompanionTheory.SaGen.NotCompact
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ {M : ℕ} (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ {K : Type} [NontriviallyNormedField K] [Algebra F K] (P : PlaceMap F K) (L : HA K σ J →* HA (AF F) σ J), IsLift P σ J L → (∀ x : HA K σ J, ((HA.mat K σ J x).1 : Matrix (Fin M) (Fin M) (K ⊗[F] E)).det = 1 → L x ∈ SUSupp σ J (P.inj 1)) → ∀ ε : AF F, ε * P.inj 1 = P.inj 1 → ∀ a b : Fin M → E, IsoPlane K σ J (incV K a) (incV K b) → ¬ IsCompact (PlaneSupp σ J ε a b) := by
  intro F E _ _ _ _ _ σ hCM M J hJ K _ _ P L hL hdet ε hε a b hiso hcomp
  obtain ⟨-, x, y, z, huu, huz⟩ := hiso
  obtain ⟨θ₀, d, B, -, -, hσθ, -, -, hB1⟩ := GlobalTheory.CompanionTheory.SaGen.Dichotomy.exists_theta hCM
  have hc : ∀ t, sigR K σ (sigR K σ t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul k e => simp [sigR, GlobalTheory.CompanionTheory.SaGen.Dichotomy.sigma_sigma hCM]
    | add s t hs ht => rw [map_add, map_add, hs, ht]
  have hJm : ∀ i j, sigR K σ (JR K J j i) = JR K J i j := fun i j => map_mem_HermR K σ J hJ.1 i j
  obtain ⟨u, hu⟩ : ∃ u : Fin M → K ⊗[F] E, u = x • incV K a + y • incV K b := ⟨_, rfl⟩
  rw [← hu] at huu huz
  have huz' : Formalism.UG.hform (sigR K σ) (JR K J) u z = 1 := huz
  have hzu : Formalism.UG.hform (sigR K σ) (JR K J) z u = 1 := by
    rw [← hform_conj _ hc _ hJm u z, huz', map_one]
  let ψ : E →ₗ[F] F := B.coord 1
  have hψ : ψ θ₀ = 1 := by
    change B.coord 1 θ₀ = 1
    rw [← hB1]
    simp
  let kk : K → K ⊗[F] E := fun r => r ⊗ₜ[F] θ₀
  have hkk : ∀ r, kk r + sigR K σ (kk r) = 0 := by
    intro r
    have : sigR K σ (kk r) = r ⊗ₜ[F] (σ θ₀) := by simp [kk, sigR]
    rw [this, hσθ, TensorProduct.tmul_neg]
    simp [kk]
  have hphi : ∀ r, phi K ψ (kk r) = r := by
    intro r
    simp [kk, phi_tmul, hψ]
  let w : Fin M → Fin M → K ⊗[F] E := fun j l => (∑ i, sigR K σ (z i) * JR K J i j) * z l
  let Φ : HA (AF F) σ J → K := fun g => ∑ j, ∑ l, phi K ψ (w j l *
    pB P (((HA.mat (AF F) σ J g).1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) j l))
  have hΦ : Continuous Φ := by
    refine continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun l _ => ?_
    have hent : Continuous fun g : HA (AF F) σ J =>
        ((HA.mat (AF F) σ J g).1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) j l :=
      (Units.continuous_val.comp continuous_subtype_val).matrix_elem j l
    exact (continuous_phi_pB P B ψ (w j l)).comp hent
  obtain ⟨C, hC⟩ := (hcomp.image hΦ).isBounded.exists_norm_le
  obtain ⟨s, hs⟩ := NormedField.exists_lt_norm K C
  set C₀ := phi K ψ (Formalism.UG.hform (sigR K σ) (JR K J) z z) with hC₀
  obtain ⟨g, hg, hgd⟩ := exists_point hc hJ.1 u (kk (s - C₀)) (hkk _) huu
  have hval : Φ (L g) = s := by
    have h1 : Φ (L g) = phi K ψ (Formalism.UG.hform (sigR K σ) (JR K J) z
        (((HA.mat K σ J g).1 : Matrix (Fin M) (Fin M) (K ⊗[F] E)).mulVec z)) := by
      rw [← sum_form]
      simp only [Φ, pB_lift P hL, map_sum, w]
    rw [h1, hg, qr_mulVec, huz', mul_one, hform_add_right, hform_smul_right, hzu, mul_one, map_add, hphi, ← hC₀]
    ring
  have hmem : L g ∈ PlaneSupp σ J ε a b := by
    obtain ⟨h1, h2⟩ := hdet g hgd
    refine ⟨⟨h1, fun i j => ?_⟩, fun t hat hbt => ?_⟩
    · rw [← h2 i j, ← mul_assoc, ← map_mul, hε]
    · apply lift_fixes P hL
      rw [hg, qr_mulVec]
      have h0 : Formalism.UG.hform (sigR K σ) (JR K J) u (incV K t) = 0 := by
        rw [hu, hform_add_left, hform_smul_left, hform_smul_left, hform_incV, hform_incV, hat, hbt]
        simp
      rw [h0, mul_zero, zero_smul, add_zero]
  have := hC (Φ (L g)) ⟨L g, hmem, rfl⟩
  rw [hval] at this
  exact absurd this (not_le.2 hs)
end GlobalTheory.CompanionTheory.SaGen.NotCompact
