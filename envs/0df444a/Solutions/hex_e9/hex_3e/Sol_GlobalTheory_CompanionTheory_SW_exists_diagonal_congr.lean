-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.exists_diagonal_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:23:45.92569+00:00
-- url     : https://prove2.me/submissions/7990e326-8b4e-4139-9ea0-5760691ab1d1

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_b7.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_QuadFiniteDimensional
import Definitions.hex_75.hex_94.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianDiagonalizeOverReducedTensor
import Theorems.hex_55.hex_74.Thm_GlobalTheory_CompanionTheory_SW_HermDiagonal_diagProp_fin
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bc.hex_1c.Thm_PIW_AdelicOrbitU_quad_exists_theta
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
namespace GlobalTheory.CompanionTheory.SW
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (R : Type) [CommRing R] [Algebra F R] [IsArtinianRing R] [IsReduced R] (n : ℕ) (S : Matrix (Fin n) (Fin n) (R ⊗[F] E)), cT (sigR R σ) S = S → IsUnit S.det → ∃ (g : GL (Fin n) (R ⊗[F] E)) (D : Fin n → Rˣ), cT (sigR R σ) (g : Matrix (Fin n) (Fin n) (R ⊗[F] E)) * S * (g : Matrix (Fin n) (Fin n) (R ⊗[F] E)) = Matrix.diagonal fun i => algebraMap R (R ⊗[F] E) (D i : R) := by
  intro F E _ _ _ _ _ σ h R _ _ _ _ n S hS hdet
  have h2 : Module.finrank F E = 2 := h.2.2.1
  have h' : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt F E σ := h
  have hσ := GlobalTheory.GaussMean.OneVec.sigma_sigma h'
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have hs : ∀ z : R ⊗[F] E, sigR R σ (sigR R σ z) = z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [sigR, hσ]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hR : ∀ r : R, sigR R σ (algebraMap R (R ⊗[F] E) r) = algebraMap R (R ⊗[F] E) r := fun r => by
    simp [sigR, Algebra.TensorProduct.algebraMap_apply]
  have hhalf : algebraMap F R (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap F R) 2, ← map_mul]
    simp
  let t : (R ⊗[F] E) →ₗ[R] R := algebraMap F R (1 / 2) • Algebra.trace R (R ⊗[F] E)
  have ht : ∀ r, t (algebraMap R (R ⊗[F] E) r) = r := fun r => by
    have := Algebra.trace_algebraMap_of_basis
      (Algebra.TensorProduct.basis R (Module.finBasisOfFinrankEq F E h2)) r
    simp only [t, LinearMap.smul_apply, this, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
    rw [← mul_assoc]
    norm_num [hhalf]
  have hfix : ∀ z, sigR R σ z = z → algebraMap R (R ⊗[F] E) (t z) = z := fun z hz => by
    have h1 : z + z = algebraMap R (R ⊗[F] E) (Algebra.trace R (R ⊗[F] E) z) := by
      have := GlobalTheory.GaussMean.OneVec.add_sigR R h' z
      rw [← this]
      exact congrArg (z + ·) hz.symm
    have h3 : algebraMap R (R ⊗[F] E) (algebraMap F R (1 / 2)) * 2 = 1 := by
      rw [← map_ofNat (algebraMap R (R ⊗[F] E)) 2, ← map_mul, hhalf, map_one]
    simp only [t, LinearMap.smul_apply, smul_eq_mul, map_mul]
    rw [← h1]
    linear_combination z * h3
  have hfixE : ∀ a : E, σ a = a ↔ a ∈ (algebraMap F E).range := fun a => by
    constructor
    · intro ha
      have h1 := GlobalTheory.GaussMean.OneVec.add_sigma h' a
      rw [ha] at h1
      refine ⟨(1 / 2) * Algebra.trace F E a, ?_⟩
      rw [map_mul, ← h1]
      simp only [one_div, map_inv₀, map_ofNat]
      field_simp
      ring
    · rintro ⟨b, rfl⟩
      exact σ.commutes b
  obtain ⟨θ, hθ0, hσθ, -, -⟩ := PIW.AdelicOrbitU.quad_exists_theta σ h2 hfixE
  have hθ : IsUnit ((1 : R) ⊗ₜ[F] θ) :=
    (IsUnit.mk0 θ hθ0).map (Algebra.TensorProduct.includeRight : E →ₐ[F] R ⊗[F] E)
  have hsθ : sigR R σ ((1 : R) ⊗ₜ[F] θ) = -((1 : R) ⊗ₜ[F] θ) := by
    simp [sigR, hσθ, TensorProduct.tmul_neg]
  have h2u : IsUnit (2 : R ⊗[F] E) := by
    have := (IsUnit.mk0 (2 : F) two_ne_zero).map (algebraMap F (R ⊗[F] E))
    rwa [map_ofNat] at this
  haveI : Module.Finite R (R ⊗[F] E) := Module.Finite.base_change F R E
  haveI : IsArtinianRing (R ⊗[F] E) := IsArtinianRing.of_finite R _
  obtain ⟨g, D, hg, hgS⟩ := HermDiagonal.diagProp_fin hs hR t ht hfix hθ hsθ h2u n S hS hdet
  exact ⟨Matrix.GeneralLinearGroup.mk'' g hg, D, hgS⟩
end GlobalTheory.CompanionTheory.SW
