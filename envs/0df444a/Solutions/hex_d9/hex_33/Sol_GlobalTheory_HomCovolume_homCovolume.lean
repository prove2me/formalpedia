-- Prove2me | solution 1 for GlobalTheory.HomCovolume.homCovolume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:03:40.191016+00:00
-- url     : https://prove2.me/submissions/d4c957d9-3485-444d-8956-93c4b69607cc

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_HomCovolume_HasCov_of_det
import Theorems.hex_07.hex_b4.Thm_GlobalTheory_HomCovolume_det_mul_mul
import Theorems.hex_b4.hex_79.Thm_GlobalTheory_HomCovolume_hasCov_mat
import Theorems.hex_11.hex_6c.Thm_GlobalTheory_HomCovolume_exists_coords
import Theorems.hex_74.hex_62.Thm_GlobalTheory_HomCovolume_det_ne_zero_of_detNorm
import Theorems.hex_a6.hex_22.Thm_GlobalTheory_HomCovolume_det_map_ne_zero
import Theorems.hex_a4.hex_c3.Thm_GlobalTheory_HomCovolume_covAt_latAt
import Theorems.hex_f7.hex_61.Thm_GlobalTheory_HomCovolume_maps_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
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
attribute [local simp] GlobalTheory.mem_prodLpLattice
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
noncomputable section
namespace GlobalTheory.HomCovolume
section General
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]
end General
section Jac
end Jac
attribute [local instance] haar_two
attribute [local instance] haar_three
section NF
variable (E : Type) [Field E] [NumberField E]
end NF
section Main
variable (E : Type) [Field E] [NumberField E]
private theorem homCovolume_eq_mul_pow (a b v Da Db : ℝ) (F r s : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hv : v ≠ 0)
    (hDa : Da ≠ 0) (hDb : Db ≠ 0) :
    a ^ s / b ^ r * v ^ (F * (r * s)) / (Da ^ (2 * s) * ((Db ^ 2)⁻¹) ^ r) =
      (a * (v ^ F) ^ r / Da ^ 2) ^ s * (v ^ (F * s) / (b * (v ^ F) ^ s / Db ^ 2)) ^ r := by
  rw [div_pow, mul_pow, div_div_eq_mul_div, div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_mul, ← pow_mul, ← pow_mul, inv_pow, ← pow_mul]
  field_simp
  ring
end Main
end GlobalTheory.HomCovolume
end
end

set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.HomCovolume
attribute [local instance] haar_two
attribute [local instance] haar_three
namespace GlobalTheory.HomCovolume
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E], IsTotallyComplex E → ∀ (r s : ℕ) (Λ : Submodule (𝓞 E) (Fin r → E)) (Λ' : Submodule (𝓞 E) (Fin s → E)), Submodule.IsLattice E Λ → Submodule.IsLattice E Λ' → ∀ (g : MatInf E r) (g' : MatInf E s), 0 < detNorm E r g → 0 < detNorm E s g' → ∀ L : Submodule ℤ (InfinitePlace E → Fin r → Fin s → ℂ), (∀ z, z ∈ L ↔ ∃ T : Matrix (Fin r) (Fin s) E, (∀ y ∈ Λ', T *ᵥ y ∈ Λ) ∧ ∀ w, Matrix.of (z w) = (Matrix.of (g w))⁻¹ * T.map w.embedding * Matrix.of (g' w)) → ∃ _ : DiscreteTopology L, IsZLattice ℝ L ∧ ZLattice.covolume L volume = covAt E r (latAt E r Λ g) ^ s * (Formalism.HermitianLatticesTheory.vInv E ^ (Formalism.HermitianLatticesTheory.fDeg E * s) / covAt E s (latAt E s Λ' g')) ^ r := by
  classical
  intro E _ _ hE r s Λ Λ' hΛl hΛ'l g g' hg hg' L hL
  obtain ⟨P, c, hP, hc, hΛ⟩ := exists_coords E Λ hΛl
  obtain ⟨P', c', hP', hc', hΛ'⟩ := exists_coords E Λ' hΛ'l
  obtain ⟨L₀, hL₀, hcov⟩ := hasCov_mat E hE (fun p : Fin r × Fin s => c p.1 / c' p.2)
    (fun p => div_ne_zero (hc p.1) (hc' p.2))
  have hgu : ∀ w, IsUnit (Matrix.of (g w)).det := fun w => isUnit_iff_ne_zero.2 (det_ne_zero_of_detNorm E hg w)
  have hgu' : ∀ w, IsUnit (Matrix.of (g' w)).det := fun w =>
    isUnit_iff_ne_zero.2 (det_ne_zero_of_detNorm E hg' w)

  have hPi : ∀ (w : InfinitePlace E) {n : Type} [Fintype n] (X : Matrix (Fin r) n ℂ),
      P⁻¹.map w.embedding * (P.map w.embedding * X) = X := by
    intro w n _ X
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hP),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  have hPi' : ∀ (w : InfinitePlace E) {n : Type} [Fintype n] (X : Matrix (Fin s) n ℂ),
      P'⁻¹.map w.embedding * (P'.map w.embedding * X) = X := by
    intro w n _ X
    rw [← Matrix.mul_assoc, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hP'),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]

  let f : InfinitePlace E → (Fin r → Fin s → ℂ) →ₗ[ℂ] (Fin r → Fin s → ℂ) := fun w =>
    { toFun := fun T => P.map w.embedding * Matrix.of (g w) * Matrix.of T *
        ((Matrix.of (g' w))⁻¹ * P'⁻¹.map w.embedding)
      map_add' := fun T U => by
        rw [show Matrix.of (T + U) = Matrix.of T + Matrix.of U from rfl, Matrix.mul_add, Matrix.add_mul]
        rfl
      map_smul' := fun a T => by
        rw [show Matrix.of (a • T) = a • Matrix.of T from rfl, Matrix.mul_smul, Matrix.smul_mul,
          RingHom.id_apply]
        rfl }
  let φ : (InfinitePlace E → Fin r → Fin s → ℂ) →ₗ[ℝ] (InfinitePlace E → Fin r → Fin s → ℂ) :=
    LinearMap.pi fun w => ((f w).restrictScalars ℝ) ∘ₗ LinearMap.proj w
  have hφ : ∀ z w, Matrix.of (φ z w) = P.map w.embedding * Matrix.of (g w) * Matrix.of (z w) *
      ((Matrix.of (g' w))⁻¹ * P'⁻¹.map w.embedding) := fun z w => rfl
  have hB1 : ∀ w, ((Matrix.of (g' w))⁻¹ * P'⁻¹.map w.embedding).det *
      (P'.map w.embedding * Matrix.of (g' w)).det = 1 := by
    intro w
    rw [← Matrix.det_mul, Matrix.mul_assoc, hPi' w, Matrix.nonsing_inv_mul _ (hgu' w), Matrix.det_one]
  have hdetφ : LinearMap.det φ = (∏ w, ‖(P.map w.embedding * Matrix.of (g w)).det‖ ^ 2) ^ s *
      ((∏ w, ‖(P'.map w.embedding * Matrix.of (g' w)).det‖ ^ 2)⁻¹) ^ r := by
    rw [LinearMap.det_pi, ← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_pow,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [LinearMap.det_restrictScalars, det_mul_mul _ _ (f w) (fun T => rfl), Algebra.norm_complex_apply,
      Complex.normSq_eq_norm_sq, norm_mul, norm_pow, norm_pow,
      eq_inv_of_mul_eq_one_left (by rw [← norm_mul, hB1 w, norm_one] :
        ‖((Matrix.of (g' w))⁻¹ * P'⁻¹.map w.embedding).det‖ *
          ‖(P'.map w.embedding * Matrix.of (g' w)).det‖ = 1)]
    ring
  have hpos : ∀ {n : ℕ} (Q : Matrix (Fin n) (Fin n) E) (h : MatInf E n), Q.det ≠ 0 → 0 < detNorm E n h →
      0 < ∏ w, ‖(Q.map w.embedding * Matrix.of (h w)).det‖ ^ 2 := by
    intro n Q h hQ hh
    refine Finset.prod_pos fun w _ => pow_pos (norm_pos_iff.2 ?_) 2
    rw [Matrix.det_mul]
    exact mul_ne_zero (det_map_ne_zero E hQ w) (det_ne_zero_of_detNorm E hh w)
  have hDa := hpos P g hP hg
  have hDb := hpos P' g' hP' hg'
  have hdetpos : 0 < LinearMap.det φ := by
    rw [hdetφ]
    exact mul_pos (pow_pos hDa _) (pow_pos (inv_pos.2 hDb) _)
  have hmem : ∀ z, z ∈ L ↔ φ z ∈ L₀ := by
    intro z
    rw [hL, hL₀]
    constructor
    · rintro ⟨T, hT, hz⟩ p
      refine ⟨(P * T * P'⁻¹) p.1 p.2, (maps_iff E Λ Λ' P c hΛ P' c' hP' hc' hΛ' T).1 hT p.1 p.2,
        fun w => ?_⟩
      have hw : Matrix.of (φ z w) = (P * T * P'⁻¹).map w.embedding := by
        rw [hφ, hz w, Matrix.map_mul, Matrix.map_mul]
        simp only [Matrix.mul_assoc]
        rw [Matrix.mul_nonsing_inv_cancel_left _ _ (hgu' w), Matrix.mul_nonsing_inv_cancel_left _ _ (hgu w)]
      exact congrFun (congrFun hw p.1) p.2
    · intro h
      choose y hy hyw using h
      refine ⟨P⁻¹ * Matrix.of (fun i k => y (i, k)) * P', ?_, fun w => ?_⟩
      · have hM : P * (P⁻¹ * Matrix.of (fun i k => y (i, k)) * P') * P'⁻¹ = Matrix.of (fun i k => y (i, k)) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hP),
            Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hP'), Matrix.mul_one]
        refine (maps_iff E Λ Λ' P c hΛ P' c' hP' hc' hΛ' _).2 fun i k => ?_
        rw [hM]
        exact hy (i, k)
      · have hM : (Matrix.of (fun i k => y (i, k))).map w.embedding = Matrix.of (φ z w) := by
          ext i k
          exact (hyw (i, k) w).symm
        rw [Matrix.map_mul, Matrix.map_mul, hM, hφ]
        simp only [Matrix.mul_assoc]
        rw [hPi w, Matrix.nonsing_inv_mul_cancel_left _ _ (hgu w), hPi' w, Matrix.nonsing_inv_mul _ (hgu' w),
          Matrix.mul_one]
  obtain ⟨hd, hz, h⟩ := HasCov.of_det φ hdetpos.ne' hmem hcov
  refine ⟨hd, hz, ?_⟩
  rw [h, abs_of_pos hdetpos, hdetφ, covAt_latAt E hE Λ P c hP hc hΛ g hg,
    covAt_latAt E hE Λ' P' c' hP' hc' hΛ' g' hg']
  have hv : 0 < Formalism.HermitianLatticesTheory.vInv E := by
    unfold Formalism.HermitianLatticesTheory.vInv
    have : (0 : ℝ) < |(discr E : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero E))
    positivity
  have hN : ∀ a : FractionalIdeal (𝓞 E)⁰ E, a ≠ 0 → (0 : ℝ) < (FractionalIdeal.absNorm a : ℝ) := by
    intro a ha
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg a)
      (Ne.symm ((FractionalIdeal.absNorm_eq_zero_iff).not.2 ha))
  have hA := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => hN _ (hc i)
  have hB := Finset.prod_pos fun k (_ : k ∈ Finset.univ) => hN _ (hc' k)
  simp only [Fintype.prod_prod_type, map_div₀, Rat.cast_div, Finset.prod_mul_distrib, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod, Finset.prod_pow]
  have hDa' : (∏ w : InfinitePlace E, ‖(P.map w.embedding * Matrix.of (g w)).det‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ => norm_ne_zero_iff.2 (by
      rw [Matrix.det_mul]; exact mul_ne_zero (det_map_ne_zero E hP w) (det_ne_zero_of_detNorm E hg w))
  have hDb' : (∏ w : InfinitePlace E, ‖(P'.map w.embedding * Matrix.of (g' w)).det‖) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w _ => norm_ne_zero_iff.2 (by
      rw [Matrix.det_mul]; exact mul_ne_zero (det_map_ne_zero E hP' w) (det_ne_zero_of_detNorm E hg' w))
  have hA' := hA.ne'
  have hB' := hB.ne'
  have hv' := hv.ne'
  rw [← pow_mul, ← pow_mul]
  exact homCovolume_eq_mul_pow _ _ _ _ _ _ _ _ hA' hB' hv' hDa' hDb'
end GlobalTheory.HomCovolume
