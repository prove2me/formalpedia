-- Prove2me | solution 1 for OAI.PiExponent.AdmissibleMatrixInterpolation.General.globalInterpolation
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T12:02:56.3519+00:00
-- url     : https://prove2.me/submissions/9f32241f-8781-4280-8255-f14e7a38336c

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_98.hex_9f.Def_PiBaseB_Ampleness_AdmissibleBlowupGeometry
import Definitions.hex_8f.hex_bf.Def_PiBaseB_Ampleness_AdmissibleBlowupMargin
import Definitions.hex_74.hex_e6.Def_PiBaseB_Ampleness_AdmissibleBlowupPolarization
import Definitions.hex_09.hex_37.Def_PiBaseB_Ampleness_AdmissibleCurveModelDegrees
import Definitions.hex_e9.hex_49.Def_PiBaseB_Ampleness_BlowupCurveMargin
import Definitions.hex_5c.hex_33.Def_PiBaseB_Approximation_AdmissibleMatrixInterpolation
import Definitions.hex_56.hex_bc.Def_PiBaseB_Geometry_AdmissibleCurveInequality
import Definitions.hex_f4.hex_dd.Def_PiBaseB_Geometry_AdmissibleCurveModel
import Definitions.hex_1d.hex_75.Def_PiBaseB_Geometry_AdmissibleCurveWeights
import Definitions.hex_d9.hex_83.Def_PiBaseB_Jets_AdmissibleJetPackets
import Definitions.hex_f3.hex_fc.Def_PiBaseB_ResearchRestrictedComparison
import Definitions.hex_88.hex_3f.Def_PiBaseB_ResearchRestrictedParameters
import Theorems.hex_47.hex_dc.Thm_OAI_PiExponent_AdmissibleBlowupMargin_uniform_margin_of_affine_curve_data
import Theorems.hex_25.hex_8e.Thm_OAI_PiExponent_AdmissibleCurveModel_existsModelData
import Theorems.hex_77.hex_9c.Thm_OAI_PiExponent_AdmissibleJetPackets_formalPackets_surjective_of_jetRestriction
import Theorems.hex_64.hex_b4.Thm_OAI_PiExponent_AffineReesCanonicalRecovery_eventually_comap_bijective_q68
import Theorems.hex_25.hex_1f.Thm_OAI_PiExponent_BlowupJetSurjectivity_eventual_blowup_jetRestriction_surjective_of_affine_recovery_q68
import Theorems.hex_26.hex_5e.Thm_OAI_PiExponent_FormalMatrixBridge_polynomialOfCoefficients_of_weighted
import Theorems.hex_2a.hex_8d.Thm_OAI_PiExponent_GeometrySupport_ProjectiveGlobalPolynomialAlgebra_vertexLaurent_dehomogenize
import Theorems.hex_d4.hex_c3.Thm_OAI_PiExponent_GradedH0_zeroth_cocycle_unique_homogeneous_polynomial
import Theorems.hex_2c.hex_e0.Thm_OAI_PiExponent_JetGeometry_ideal_pow_le_rationalWeightedIdeal
import Theorems.hex_41.hex_b2.Thm_OAI_PiExponent_JetGeometry_rationalWeightedIdeal_mul_le
import Theorems.hex_09.hex_b9.Thm_OAI_PiExponent_NumericalAmpleness_ample_finite_projective_embedding
import Theorems.hex_6a.hex_dd.Thm_OAI_PiExponent_NumericalAmpleness_isAmple_of_integral_closed_restrictions_q68
import Theorems.hex_c3.hex_c7.Thm_OAI_PiExponent_NumericalAmpleness_isAmple_of_lower_numerical_criterion_q68
import Theorems.hex_8f.hex_8e.Thm_OAI_PiExponent_ProjectiveSectionExtension_eventual_projective_pullbackPowerSection_surjective_q68
import Theorems.hex_da.hex_31.Thm_OAI_PiExponent_ProperAmpleFiniteDimension_exists_dimension_bound_of_proper_ample
import Theorems.hex_2c.hex_af.Thm_OAI_PiExponent_WeightedPullbackDegree_pullback_supportBound
import Theorems.hex_3a.hex_d4.Thm_OAI_PiExponentSeshadri_Projective_coordinateTupleCoefficient_restrictVertex
/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

open OAI OAI.PiExponent

namespace OAI.PiExponent.InterpolationDatum
noncomputable section
open scoped BigOperators
variable (d : InterpolationDatum)

@[simp] lemma curveJetWeights_succ (i : Fin d.m) :
    d.curveJetWeights i.succ = d.rationalWeight (i.val + 1) / d.theta := rfl

end
end OAI.PiExponent.InterpolationDatum


namespace OAI

namespace PiExponent.FormalLogTruncation

open MvPowerSeries
open scoped BigOperators

variable {R : Type*} [CommRing R]

theorem liftSeries_eq_toMvPowerSeries (m : ℕ) (f : PowerSeries R) :
    FormalLogJet.liftSeries m f = f.toMvPowerSeries (0 : Fin (m+1)) := by
  classical
  let e : Unit ↪ Fin (m+1) := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
  ext d
  rw [FormalLogJet.coeff_liftSeries]
  change (if d.tail = 0 then PowerSeries.coeff (d 0) f else 0) = coeff d (rename e f)
  by_cases ht : d.tail = 0
  · rw [if_pos ht]
    have hd : d = Finsupp.single 0 (d 0) := by
      calc
        d = Finsupp.cons (d 0) d.tail := (Finsupp.cons_tail d).symm
        _ = Finsupp.single 0 (d 0) := by rw [ht, Finsupp.cons_zero_eq_single_zero]
    have he : Finsupp.embDomain e (Finsupp.single () (d 0)) = Finsupp.single 0 (d 0) := by
      rw [Finsupp.embDomain_single]
      rfl
    conv_rhs => rw [hd, ← he, coeff_embDomain_rename]
    rfl
  · rw [if_neg ht]
    symm
    apply coeff_rename_eq_zero
    rintro ⟨x, hx⟩
    have hx' : x = Finsupp.single () (x ()) := by ext; simp
    rw [hx', Finsupp.mapDomain_single] at hx
    apply ht
    rw [← hx]
    ext i
    change (Finsupp.single (0 : Fin (m+1)) (x ())) i.succ = 0
    exact Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)

@[simp] theorem shiftMap_liftSeries {m : ℕ} (tail : Fin m → PowerSeries R)
    (ht : ∀ i, PowerSeries.constantCoeff (tail i) = 0) (f : PowerSeries R) :
    shiftMap tail ht (FormalLogJet.liftSeries m f) = FormalLogJet.liftSeries m f := by
  rw [liftSeries_eq_toMvPowerSeries, shiftMap_toMvPowerSeries]

open JetGeometry

theorem rationalWeightedIdeal_prod {σ ι : Type*} (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i)
    (s : Finset ι) (f : ι → MvPowerSeries σ R) (c : ι → ℚ)
    (hf : ∀ i ∈ s, f i ∈ rationalWeightedIdeal v hv (c i)) :
    ∏ i ∈ s, f i ∈ rationalWeightedIdeal v hv (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro d hd
    simp only [Finset.sum_empty] at hd
    exact False.elim ((not_lt_of_ge (rational_weight_nonneg v hv d)) hd)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Ideal.mul_le.mp (rationalWeightedIdeal_mul_le v hv (c i) (∑j∈s,c j))
      _ (hf i (Finset.mem_insert_self _ _)) _
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem subst_mem_rationalWeightedIdeal {σ τ : Type*}
    (w : σ → ℚ) (v : τ → ℚ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (a : σ → MvPowerSeries τ R) (ha : HasSubst a)
    (hweight : ∀ i, a i ∈ rationalWeightedIdeal v hv (w i))
    (H : ℚ) (f : MvPowerSeries σ R) (hf : f ∈ rationalWeightedIdeal w hw H) :
    subst a f ∈ rationalWeightedIdeal v hv H := by
  classical
  intro d hd
  rw [coeff_subst ha]
  apply finsum_eq_zero_of_forall_eq_zero
  intro e
  by_cases he : coeff e f = 0
  · rw [he, zero_smul]
  have hHe : H ≤ Finsupp.weight w e := le_of_not_gt (fun h => he (hf e h))
  have hprod : e.prod (fun i n => a i ^ n) ∈
      rationalWeightedIdeal v hv (Finsupp.weight w e) := by
    rw [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
    apply rationalWeightedIdeal_prod
    intro i hi
    have hp := Ideal.pow_mem_pow (hweight i) (e i)
    have hh := ideal_pow_le_rationalWeightedIdeal v hv
      (rationalWeightedIdeal v hv (w i)) (w i) le_rfl (e i) hp
    simpa only [nsmul_eq_mul] using hh
  rw [hprod d (hd.trans_le hHe), smul_zero]

theorem X_mem_rationalWeightedIdeal {σ : Type*} (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i)
    (i : σ) : (X i : MvPowerSeries σ R) ∈ rationalWeightedIdeal v hv (v i) := by
  classical
  intro d hd
  rw [coeff_X]
  split_ifs with he
  · subst d
    simp only [Finsupp.weight_single, one_nsmul] at hd
    exact False.elim (lt_irrefl _ hd)
  · rfl

theorem shiftMap_mem_rationalWeightedIdeal {m : ℕ} (tail : Fin m → PowerSeries R)
    (ht : ∀ i, PowerSeries.constantCoeff (tail i) = 0)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 ≤ v i)
    (hweight : ∀ i, (tail i).toMvPowerSeries (0 : Fin (m+1)) ∈
      rationalWeightedIdeal v hv (v i.succ)) (H : ℚ)
    (f : MvPowerSeries (Fin (m+1)) R) (hf : f ∈ rationalWeightedIdeal v hv H) :
    shiftMap tail ht f ∈ rationalWeightedIdeal v hv H := by
  rw [shiftMap_apply]
  apply subst_mem_rationalWeightedIdeal v v hv hv _ (shiftVars_hasSubst tail ht) _ H f hf
  intro i
  cases i using Fin.cases with
  | zero => exact X_mem_rationalWeightedIdeal v hv 0
  | succ i => exact Ideal.add_mem _ (X_mem_rationalWeightedIdeal v hv i.succ) (hweight i)

theorem rationalCoefficientPacket_eq_iff {σ : Type*} (v : σ → ℚ)
    (hv : ∀ i, 0 ≤ v i) (H : ℚ) (f g : MvPowerSeries σ R) :
    rationalCoefficientPacket v H f = rationalCoefficientPacket v H g ↔
      f - g ∈ rationalWeightedIdeal v hv H := by
  constructor
  · intro h d hd
    exact sub_eq_zero.mpr (congrFun h ⟨d,hd⟩)
  · intro h
    funext d
    exact sub_eq_zero.mp (h d.val d.property)

theorem rationalCoefficientPacket_surjective {σ : Type*} (v : σ → ℚ) (H : ℚ) :
    Function.Surjective (rationalCoefficientPacket (R := R) v H) := by
  classical
  intro p
  refine ⟨fun d => if hd : Finsupp.weight v d < H then p ⟨d,hd⟩ else 0, ?_⟩
  funext d
  exact dif_pos d.property

theorem shiftEquiv_mem_iff {m : ℕ} (tail : Fin m → PowerSeries R)
    (ht : ∀ i, PowerSeries.constantCoeff (tail i) = 0)
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 ≤ v i)
    (hweight : ∀ i, (tail i).toMvPowerSeries (0 : Fin (m+1)) ∈
      rationalWeightedIdeal v hv (v i.succ)) (H : ℚ) (f) :
    shiftEquiv tail ht f ∈ rationalWeightedIdeal v hv H ↔
      f ∈ rationalWeightedIdeal v hv H := by
  have hn : ∀ i, (-tail i).toMvPowerSeries (0 : Fin (m+1)) ∈
      rationalWeightedIdeal v hv (v i.succ) := by
    intro i
    rw [map_neg]
    intro d hd
    rw [map_neg, hweight i d hd, neg_zero]
  constructor
  · intro hf
    have h := shiftMap_mem_rationalWeightedIdeal (fun i => -tail i)
      (by simp [ht]) v hv hn H _ hf
    change (shiftEquiv tail ht).symm (shiftEquiv tail ht f) ∈ _ at h
    simpa only [AlgEquiv.symm_apply_apply] using h
  · exact shiftMap_mem_rationalWeightedIdeal tail ht v hv hweight H f

theorem logTail_mem_rationalWeightedIdeal {m : ℕ} (v : Fin (m+1) → ℚ)
    (hv : ∀ i, 0 ≤ v i) (T : ℕ) (H : ℚ) (hT : H ≤ (T : ℚ) * v 0) :
    (logTail T).toMvPowerSeries (0 : Fin (m+1)) ∈ rationalWeightedIdeal v hv H := by
  intro d hd
  rw [← liftSeries_eq_toMvPowerSeries, FormalLogJet.coeff_liftSeries]
  split_ifs with ht
  · have he : d = Finsupp.single 0 (d 0) := by
      calc
        d = Finsupp.cons (d 0) d.tail := (Finsupp.cons_tail d).symm
        _ = Finsupp.single 0 (d 0) := by rw [ht, Finsupp.cons_zero_eq_single_zero]
    have hdeg : (d 0 : ℚ) * v 0 < H := by
      calc
        (d 0 : ℚ) * v 0 = Finsupp.weight v (Finsupp.single 0 (d 0)) := by
          rw [Finsupp.weight_single, nsmul_eq_mul]
        _ = Finsupp.weight v d := congrArg _ he.symm
        _ < H := hd
    apply coeff_logTail_eq_zero
    by_contra hn
    have hcast : (T : ℚ) ≤ d 0 := by exact_mod_cast (Nat.le_of_not_gt hn)
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hcast (hv 0)).trans' hT)) hdeg
  · rfl

theorem shiftMap_truncatedFormalJet {m : ℕ} (c : Fin m → ℂ) (T : Fin m → ℕ)
    (P : PiExponentApprox.FramePolynomial m) :
    shiftMap (fun i => logTail (T i)) (fun i => logTail_constantCoeff (T i))
      (truncatedFormalJet c T P) = FormalLogJet.formalJet c P := by
  have he : (shiftMap (fun i => logTail (T i)) (fun i => logTail_constantCoeff (T i))).comp
      (truncatedFormalJet c T) = FormalLogJet.formalJet c := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [AlgHom.comp_apply, truncatedFormalJet, MvPolynomial.aeval_X,
        Fin.cases_zero, FormalLogJet.formalJet_Y, map_add, map_one, shiftMap_X_zero]
    | succ i =>
      simp only [AlgHom.comp_apply, truncatedFormalJet, MvPolynomial.aeval_X,
        Fin.cases_succ, FormalLogJet.formalJet_X, map_add,
        shiftMap_X_succ, shiftMap_liftSeries]
      rw [← liftSeries_eq_toMvPowerSeries, logTail, map_sub, FormalLogJet.formalLog]
      have hc : shiftMap (fun i => logTail (T i)) (fun i => logTail_constantCoeff (T i))
          (C (c i)) = C (c i) := (shiftMap _ _).commutes (c i)
      rw [hc]
      ring
  exact DFunLike.congr_fun he P

theorem packets_surjective_comp_equiv {σ α J : Type*} (v : σ → ℚ)
    (hv : ∀ i, 0 ≤ v i) (H : ℚ)
    (e : MvPowerSeries σ R ≃ₐ[R] MvPowerSeries σ R)
    (he : ∀ f ∈ rationalWeightedIdeal v hv H, e f ∈ rationalWeightedIdeal v hv H)
    (f : α → J → MvPowerSeries σ R)
    (hf : Function.Surjective (fun a j => rationalCoefficientPacket v H (f a j))) :
    Function.Surjective (fun a j => rationalCoefficientPacket v H (e (f a j))) := by
  intro p
  choose F hF using fun j => rationalCoefficientPacket_surjective (R := R) v H (p j)
  obtain ⟨a,ha⟩ := hf (fun j => rationalCoefficientPacket v H (e.symm (F j)))
  refine ⟨a, ?_⟩
  funext j
  have hdiff := he _ ((rationalCoefficientPacket_eq_iff v hv H _ _).mp (congrFun ha j))
  rw [map_sub, e.apply_symm_apply] at hdiff
  exact ((rationalCoefficientPacket_eq_iff v hv H _ _).mpr hdiff).trans (hF j)

theorem packets_surjective_comp_equiv_iff {σ α J : Type*} (v : σ → ℚ)
    (hv : ∀ i, 0 ≤ v i) (H : ℚ)
    (e : MvPowerSeries σ R ≃ₐ[R] MvPowerSeries σ R)
    (he : ∀ f ∈ rationalWeightedIdeal v hv H, e f ∈ rationalWeightedIdeal v hv H)
    (hi : ∀ f ∈ rationalWeightedIdeal v hv H, e.symm f ∈ rationalWeightedIdeal v hv H)
    (f : α → J → MvPowerSeries σ R) :
    Function.Surjective (fun a j => rationalCoefficientPacket v H (e (f a j))) ↔
      Function.Surjective (fun a j => rationalCoefficientPacket v H (f a j)) := by
  constructor
  · intro h
    simpa only [e.symm_apply_apply] using
      packets_surjective_comp_equiv v hv H e.symm hi (fun a j => e (f a j)) h
  · exact packets_surjective_comp_equiv v hv H e he f

theorem formalLog_packets_surjective_iff_truncated {m : ℕ} {α J : Type*}
    (v : Fin (m+1) → ℚ) (hv : ∀ i, 0 ≤ v i) (H : ℚ)
    (T : Fin m → ℕ) (hT : ∀ i, v i.succ ≤ (T i : ℚ) * v 0)
    (c : J → Fin m → ℂ) (P : α → PiExponentApprox.FramePolynomial m) :
    Function.Surjective (fun a j => rationalCoefficientPacket v H (FormalLogJet.formalJet (c j) (P a))) ↔
      Function.Surjective (fun a j => rationalCoefficientPacket v H (truncatedFormalJet (c j) T (P a))) := by
  let tail := fun i => logTail (T i)
  let ht := fun i => logTail_constantCoeff (T i)
  let e := shiftEquiv tail ht
  have hw : ∀ i, (tail i).toMvPowerSeries (0 : Fin (m+1)) ∈
      rationalWeightedIdeal v hv (v i.succ) :=
    fun i => logTail_mem_rationalWeightedIdeal v hv (T i) (v i.succ) (hT i)
  have he : ∀ f ∈ rationalWeightedIdeal v hv H, e f ∈ rationalWeightedIdeal v hv H :=
    fun f hf => (shiftEquiv_mem_iff tail ht v hv hw H f).mpr hf
  have hi : ∀ f ∈ rationalWeightedIdeal v hv H, e.symm f ∈ rationalWeightedIdeal v hv H := by
    intro f hf
    apply (shiftEquiv_mem_iff tail ht v hv hw H (e.symm f)).mp
    change e (e.symm f) ∈ rationalWeightedIdeal v hv H
    simpa only [AlgEquiv.apply_symm_apply] using hf
  have hh := packets_surjective_comp_equiv_iff v hv H e he hi
    (fun a j => truncatedFormalJet (c j) T (P a))
  simpa only [e, tail, ht, shiftEquiv_apply, shiftMap_truncatedFormalJet] using hh

end PiExponent.FormalLogTruncation

end OAI


namespace OAI

open scoped BigOperators

namespace PiExponent.InterpolationMatrix

theorem sectionImage_coeff {m : ℕ} {C : Type*} [Fintype C]
    (r : Fin m → ℂ) (G : Fin m → Polynomial ℂ)
    (h : C → ℕ) (a : C → Fin m → ℕ) (x : C → ℂ)
    (j s : ℕ) (b : Fin m → ℕ) :
    ((sectionImage r G h a x j).coeff (exponentVector b)).coeff s =
      ∑ c, entry r G j s b (h c) (a c) * x c := by
  classical
  simp only [sectionImage, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, entry]
  apply Finset.sum_congr rfl
  intro c hc
  exact mul_comm _ _

theorem linearEvaluation_apply {m : ℕ} (K : ℕ) (w0 v0 θ : ℝ)
    (w : Fin m → ℝ) (H : ℝ) (r : Fin m → ℂ) (G : Fin m → Polynomial ℂ)
    (x : Column w0 w H → ℂ) (ρ : Row K v0 θ w H) :
    linearEvaluation K w0 v0 θ w H r G x ρ =
      ∑ c, entry r G ρ.1.val (ρ.2.1 0) (fun i => ρ.2.1 i.succ)
        (c.1 0) (fun i => c.1 i.succ) * x c := rfl

theorem linearEvaluation_eq_coeff {m : ℕ} (K : ℕ) (w0 v0 θ : ℝ)
    (w : Fin m → ℝ) (H : ℝ) (r : Fin m → ℂ) (G : Fin m → Polynomial ℂ)
    (x : Column w0 w H → ℂ) (ρ : Row K v0 θ w H) :
    linearEvaluation K w0 v0 θ w H r G x ρ =
      ((sectionImage r G (fun c : Column w0 w H => c.1 0)
        (fun c i => c.1 i.succ) x ρ.1.val).coeff
          (exponentVector (fun i => ρ.2.1 i.succ))).coeff (ρ.2.1 0) := by
  rw [linearEvaluation_apply, sectionImage_coeff]

end PiExponent.InterpolationMatrix

end OAI


namespace OAI

open scoped BigOperators
open Filter Topology

namespace PiExponent

theorem literalJetSubstitution_monomial {m : ℕ} (r : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (j : ℕ) (e : Fin (m + 1) → ℕ) (z : ℂ) :
    literalJetSubstitution r G j
      (MvPolynomial.monomial (InterpolationMatrix.exponentVector e) z) =
      MvPolynomial.C (Polynomial.C z) *
        InterpolationMatrix.monomialImage r G j (e 0) (fun i => e i.succ) := by
  classical
  rw [literalJetSubstitution, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
  simp only [InterpolationMatrix.exponentVector_apply, Fin.cases_zero, Fin.cases_succ,
    InterpolationMatrix.monomialImage, ← map_pow]
  rfl

theorem literalJetSubstitution_polynomialOfCoefficients {m : ℕ}
    (S : Finset (Fin (m + 1) → ℕ)) (x : S → ℂ)
    (r : Fin m → ℂ) (G : Fin m → Polynomial ℂ) (j : ℕ) :
    literalJetSubstitution r G j (polynomialOfCoefficients S x) =
      InterpolationMatrix.sectionImage r G (fun c : S => c.val 0)
        (fun c i => c.val i.succ) x j := by
  classical
  change literalJetSubstitution r G j
    (∑ exponent : S, MvPolynomial.monomial
      (InterpolationMatrix.exponentVector exponent.val) (x exponent)) = _
  simp only [map_sum, literalJetSubstitution_monomial, InterpolationMatrix.sectionImage]

end PiExponent

end OAI


namespace OAI

noncomputable section

namespace PiExponent.FormalMatrixBridge

theorem coeff_commAlgEquiv {R σ τ : Type*} [CommRing R]
    (p : MvPolynomial σ (MvPolynomial τ R)) (b : σ →₀ ℕ) (c : τ →₀ ℕ) :
    ((MvPolynomial.commAlgEquiv R σ τ p).coeff c).coeff b = (p.coeff b).coeff c := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | monomial d a =>
    induction a using MvPolynomial.induction_on' with
    | add a e ha he =>
      simpa only [map_add, MvPolynomial.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        using congrArg₂ (· + ·) ha he
    | monomial e r =>
      have hs : MvPolynomial.commAlgEquiv R σ τ
          (MvPolynomial.monomial d (MvPolynomial.monomial e r)) =
          MvPolynomial.monomial e (MvPolynomial.monomial d r) :=
        AddMonoidAlgebra.commAlgEquiv_single_single (R := R) d e r
      rw [hs]
      simp only [MvPolynomial.coeff_monomial]
      split_ifs <;> simp_all

theorem coeff_nestedPolynomialSwap {R : Type*} [CommRing R] {m : ℕ}
    (p : MvPolynomial (Fin m) (Polynomial R)) (s : ℕ) (b : Fin m →₀ ℕ) :
    ((nestedPolynomialSwap R m p).coeff s).coeff b = (p.coeff b).coeff s := by
  change ((MvPolynomial.uniqueAlgEquiv (MvPolynomial (Fin m) R) Unit
    (MvPolynomial.commAlgEquiv R (Fin m) Unit
      (MvPolynomial.mapAlgEquiv (Fin m) (MvPolynomial.uniqueAlgEquiv R Unit).symm p))).coeff s).coeff b = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv, coeff_commAlgEquiv]
  rw [MvPolynomial.mapAlgEquiv_apply, MvPolynomial.coeff_map]
  change (((MvPolynomial.uniqueAlgEquiv R Unit).symm (p.coeff b)).coeff
    (Finsupp.single () s)) = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv_symm]
  simp

end PiExponent.FormalMatrixBridge

end

end OAI


namespace OAI

noncomputable section

namespace PiExponent.WeightedCompactification

open MvPolynomial AlgebraicGeometry CategoryTheory Topology

universe u
variable {R ι σ : Type u} [CommRing R]

theorem affineChartMap_range (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1) :
    Set.range (affineChartMap (R := R) a z hz coordinate hcoordinate) =
      (Proj.basicOpen (imageGrade (R := R) a) (imageCoordinate a z) : Set (Proj (imageGrade (R := R) a))) := by
  let e := constantProjectiveChartIso (R := R) a z hz coordinate hcoordinate
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (e.inv y).2
  · intro hx
    refine ⟨e.hom ⟨x, hx⟩, ?_⟩
    change ((e.hom ≫ e.inv) ⟨x, hx⟩).1 = x
    simp only [Iso.hom_inv_id]
    rfl

end PiExponent.WeightedCompactification

end

end OAI


namespace OAI

noncomputable section

namespace PiExponent.WeightedCompactification

open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective PiExponentSeshadri.Frames

variable {R ι σ : Type} [CommRing R]

theorem coordinateSection_isoOpen (a : σ → ι →₀ ℕ) (i : σ) :
    PiExponentSeshadri.SectionOpens.isoOpen (coordinateSection (R := R) a i) =
      Proj.basicOpen (imageGrade a) (imageCoordinate a i) := by
  have h := pullback_isoOpen_eq (ProjectiveO1.lineBundle (R := R) (σ := σ))
    (ProjectiveO1.coordinateSection i) (projectiveMonomialMap a)
  rw [ProjectiveO1.coordinateSection_isoOpen] at h
  exact h

end PiExponent.WeightedCompactification

end

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

namespace PiExponent.WeightedHomogeneousSubstitution
noncomputable section
open scoped BigOperators
open MvPolynomial
open WeightedSliceDegree
open PiExponentSeshadri.Projective

variable {σ ι K : Type*}

theorem admissible_exponent_budget  (d : OAI.PiExponent.InterpolationDatum)
    (j : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.Index d) :
    Finsupp.weight (fun i => (d.curveDegreeWeights i : ℝ))
      (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exponents d j) ≤ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius := by
  have hq := (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).budget d.curveDegreeWeights_pos j
  have hr : (∑ i, (d.curveDegreeWeights i : ℝ) *
      (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exponents d j i : ℝ)) ≤
      (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius := by
    exact_mod_cast hq
  simpa only [Finsupp.weight_eq_sum, nsmul_eq_mul, mul_comm] using hr

end
end PiExponent.WeightedHomogeneousSubstitution

end OAI


namespace OAI

noncomputable section

namespace PiExponent.GeometrySupport.ProjectiveLaurentVertex

section

attribute [local instance] Classical.propDecidable
open scoped BigOperators
open PiExponent.ProjectiveMonomialCech

variable {ι : Type*} [Fintype ι]

variable {R : Type*} [CommRing R]

theorem vertexLaurent_injective (i : ι) (d : ℤ) :
    Function.Injective (vertexLaurent (R := R) i d) :=
  Subtype.val_injective.comp (vertexPolynomialEquiv i d).injective

end

section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open PiExponent.ProjectiveMonomialCech
variable {ι R : Type*} [Fintype ι] [CommRing R]

end

section
variable {ι R : Type*} [Fintype ι] [CommRing R]

end

attribute [local instance] Classical.propDecidable
open scoped BigOperators
open PiExponent.ProjectiveMonomialCech
variable {ι R : Type*} [Fintype ι] [CommRing R]

end PiExponent.GeometrySupport.ProjectiveLaurentVertex

end

end OAI


namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
variable {X : Scheme.{0}}

theorem isAmple_of_global_frame_affine [IsAffine X] (L : LineBundle X)
    (e : L.sheaf ≅ structureSheaf X) : L.IsAmple := by
  intro x V hx
  obtain ⟨r,hr,hxr⟩ := (isAffineOpen_top X).exists_basicOpen_le ⟨x,hx⟩ (by trivial)
  let E := globalPowerFrame e 1
  let s : GlobalSections X (L.pow 1).sheaf := scalarEnd r ≫ E.inv
  have he : coefficient E s = r := by
    have hcomp : (scalarEnd r ≫ E.inv) ≫ E.hom = scalarEnd r := by
      exact (Category.assoc (scalarEnd r) E.inv E.hom).trans
        ((congrArg (fun g : structureSheaf X ⟶ structureSheaf X => scalarEnd r ≫ g)
          E.inv_hom_id).trans (Category.comp_id (scalarEnd r)))
    exact (congrArg (fun f : structureSheaf X ⟶ structureSheaf X => endValue f)
      hcomp).trans (endValue_scalarEnd r)
  have hopen : sectionOpen X s = X.basicOpen r := by
    change PiExponentSeshadri.SectionOpens.isoOpen s = _
    exact (isoOpen_eq_basicOpen E s).trans (congrArg X.basicOpen he)
  exact ⟨1,by decide,s,hopen.symm ▸ hxr,hopen.le.trans hr,hopen.symm ▸ (isAffineOpen_top X).basicOpen r⟩

theorem isAmple_of_proper_dimension_zero [IsLocallyNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (hdim : topologicalKrullDim X ≤ 0) (L : LineBundle X) : L.IsAmple := by
  let : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : Finite X := finite_of_compact_of_discrete
  let : IsAffine X := proper_finite_scheme_isAffine p
  obtain ⟨e⟩ := PiExponentSeshadri.FiniteSupport.lineBundle_trivial L
  exact isAmple_of_global_frame_affine L e

end
end PiExponent.NumericalAmpleness

end OAI


namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry

theorem curveDegree_mapClosed {X Y : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of ℂ))
    (L : LineBundle X) (i : Y ⟶ X) [IsClosedImmersion i] (C : IntegralCurve Y) :
    curveDegree p L (C.mapClosed i) = curveDegree (i ≫ p) (L.pullback i) C := by
  unfold curveDegree IntegralCurve.mapClosed LineBundle.pullback
  simp only [Category.assoc]
  congr 1
  exact eulerCharacteristic_iso (C.embedding ≫ i ≫ p)
    ((Scheme.Modules.pullbackComp C.embedding i).app L.sheaf).symm 1

theorem uniform_curve_margin_restrict {X Y : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (L H : LineBundle X) (ε : ℝ)
    (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ))
    (i : Y ⟶ X) [IsClosedImmersion i] :
    ∀ C : IntegralCurve Y,
      ε * (curveDegree (i ≫ p) (H.pullback i) C : ℝ) ≤
        (curveDegree (i ≫ p) (L.pullback i) C : ℝ) := by
  intro C
  simpa only [curveDegree_mapClosed] using hmargin (C.mapClosed i)

end
end PiExponent.NumericalAmpleness

end OAI


namespace OAI

noncomputable section
namespace PiExponent.ProperAmpleFiniteDimension
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective

section Graded
variable {A S : Type*} [CommRing A] [SetLike S A] [AddSubmonoidClass S A]
    (G : ℕ → S) [GradedRing G]

end Graded

theorem closedImmersion_dimension_le {X Y : Scheme} (i : X ⟶ Y)
    [IsClosedImmersion i] : topologicalKrullDim X ≤ topologicalKrullDim Y :=
  i.isEmbedding.isInducing.topologicalKrullDim_le

end PiExponent.ProperAmpleFiniteDimension

end

end OAI


namespace OAI

open Set
open scoped Pointwise

namespace PiExponent.NefAmple

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]

theorem combination_denominator_pos {a σ : ℝ} (ha : 1 < a) (hσ : 0 < σ) :
    0 < a * (1 + σ) - 1 := by
  have hp : 0 < a * σ := mul_pos (zero_lt_one.trans ha) hσ
  nlinarith

end PiExponent.NefAmple

end OAI


namespace OAI

noncomputable section
namespace PiExponent.IdealSectionRestriction
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.IdealModule
variable {X Y : Scheme.{0}}

theorem sectionsEquiv_inclusion (I : Y.IdealSheafData) (f : X ⟶ Y)
    [IsOpenImmersion f] (U : X.Opens) (s : Γ(closedModule I, f ''ᵁ U)) :
    (closedInclusion (I.comap f)).app U (sectionsEquiv I f U s) =
      (f.appIso U).hom ((closedInclusion I).app (f ''ᵁ U) s) := by
  have h := congrArg (fun g => g.app U s) (restrictedToClosed_inclusion I f)
  exact h

theorem inclusion_injective (I : Y.IdealSheafData) (U : Y.Opens) :
    Function.Injective ((closedInclusion I).app U) := by
  let : Mono (closedInclusion I).val := inferInstanceAs
    (Mono ((Scheme.Modules.toPresheafOfModules Y).map (closedInclusion I)))
  exact PresheafOfModules.injective_of_mono (closedInclusion I).val (op U)

theorem pullback_inclusion (f : X ⟶ Y) [QuasiCompact f] (I : Y.IdealSheafData)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ f ⁻¹ᵁ U)
    (s : Γ(closedModule I,U)) :
    (closedInclusion (I.comap f)).app V (pullback f I U V h s) =
      f.appLE U V h ((closedInclusion I).app U s) := by
  have hn := PresheafOfModules.naturality_apply (closedInclusion (I.comap f)).val
    (homOfLE h).op ((GeometrySupport.IdealPullbackMap.comap f I).app U s)
  change (closedInclusion (I.comap f)).app V (pullback f I U V h s) =
    X.presheaf.map (homOfLE h).op
      ((closedInclusion (I.comap f)).app (f ⁻¹ᵁ U)
        ((GeometrySupport.IdealPullbackMap.comap f I).app U s)) at hn
  have he := congrArg (fun g => g.app U s)
    (GeometrySupport.IdealPullbackMap.comap_inclusion f I)
  exact hn.trans (congrArg (X.presheaf.map (homOfLE h).op) he)

theorem idealCongr_inclusion {I J : Y.IdealSheafData} (h : I = J) (U : Y.Opens)
    (s : Γ(closedModule I,U)) :
    (closedInclusion J).app U (idealCongr h U s) = (closedInclusion I).app U s := by
  subst J
  rfl

theorem pullback_self (f : X ⟶ Y) [QuasiCompact f] (I : Y.IdealSheafData)
    (U : Y.Opens) :
    pullback f I U (f ⁻¹ᵁ U) le_rfl =
      ((GeometrySupport.IdealPullbackMap.comap f I).app U).hom := by
  ext s
  exact congrArg (fun a => a ((GeometrySupport.IdealPullbackMap.comap f I).app U s))
    ((closedModule (I.comap f)).presheaf.map_id (op (f ⁻¹ᵁ U)))

theorem pullback_bijective_iff_comap (f : X ⟶ Y) [QuasiCompact f]
    (I : Y.IdealSheafData) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) (he : V = f ⁻¹ᵁ U) :
    Function.Bijective (pullback f I U V h) ↔
      Function.Bijective ((GeometrySupport.IdealPullbackMap.comap f I).app U) := by
  subst V
  rw [pullback_self]
  rfl

end PiExponent.IdealSectionRestriction

end

end OAI


namespace OAI

noncomputable section

namespace PiExponent.FormalMatrixBridge

open MvPowerSeries
open scoped BigOperators

@[simp] theorem coeff_flatten {m : ℕ}
    (p : MvPolynomial (Fin m) (Polynomial ℂ)) (d : Fin (m+1) →₀ ℕ) :
    coeff d (flatten m p) = (p.coeff d.tail).coeff (d 0) := by
  change ((MvPolynomial.finSuccEquiv ℂ m).symm (nestedPolynomialSwap ℂ m p)).coeff d = _
  rw [← Finsupp.cons_tail d, ← MvPolynomial.finSuccEquiv_coeff_coeff,
    AlgEquiv.apply_symm_apply]
  exact coeff_nestedPolynomialSwap p (d 0) d.tail

@[simp] theorem flatten_C {m : ℕ} (p : Polynomial ℂ) :
    flatten m (MvPolynomial.C p) = FormalLogJet.liftSeries m (p : PowerSeries ℂ) := by
  classical
  ext d
  rw [coeff_flatten, FormalLogJet.coeff_liftSeries]
  simp only [MvPolynomial.coeff_C, Polynomial.coeff_coe]
  split_ifs <;> simp_all

@[simp] theorem flatten_X {m : ℕ} (i : Fin m) :
    flatten m (MvPolynomial.X i) = X i.succ := by
  classical
  ext d
  rw [coeff_flatten, MvPolynomial.coeff_X, coeff_X]
  have hd : d = Finsupp.single i.succ 1 ↔
      d.tail = Finsupp.single i 1 ∧ d 0 = 0 := by
    conv_lhs => rw [← Finsupp.cons_tail d]
    exact Finsupp.cons_eq_single_succ_iff i
  simp only [hd]
  by_cases ht : Finsupp.single i 1 = d.tail
  · rw [if_pos ht]
    have ht' : d.tail = Finsupp.single i 1 := ht.symm
    simp only [ht', true_and, Polynomial.coeff_one]
  · rw [if_neg ht, Polynomial.coeff_zero]
    have ht' : ¬ d.tail = Finsupp.single i 1 := Ne.symm ht
    simp only [ht', false_and, ite_false]

theorem flatten_literalJetSubstitution {m : ℕ}
    (r : Fin m → ℂ) (T : Fin m → ℕ) (j : ℕ)
    (p : PiExponentApprox.FramePolynomial m) :
    flatten m (literalJetSubstitution r
      (fun i => InterpolationMatrix.truncatedLog (T i)) j p) =
      FormalLogTruncation.truncatedFormalJet (fun i => (j : ℂ) * r i) T p := by
  have hh : (flatten m).comp
      (literalJetSubstitution r (fun i => InterpolationMatrix.truncatedLog (T i)) j) =
        FormalLogTruncation.truncatedFormalJet (fun i => (j : ℂ) * r i) T := by
    ext i
    cases i using Fin.cases with
    | zero =>
      simp [literalJetSubstitution, FormalLogTruncation.truncatedFormalJet]
    | succ i =>
      simp [literalJetSubstitution, FormalLogTruncation.truncatedFormalJet,
        InterpolationMatrix.truncatedLog, add_assoc, add_left_comm, add_comm]
  exact DFunLike.congr_fun hh p

theorem coeff_truncatedFormalJet {m : ℕ}
    (r : Fin m → ℂ) (T : Fin m → ℕ) (j : ℕ)
    (p : PiExponentApprox.FramePolynomial m) (d : Fin (m+1) →₀ ℕ) :
    coeff d (FormalLogTruncation.truncatedFormalJet
      (fun i => (j : ℂ) * r i) T p) =
      ((literalJetSubstitution r (fun i => InterpolationMatrix.truncatedLog (T i)) j p).coeff
        d.tail).coeff (d 0) := by
  rw [← flatten_literalJetSubstitution, coeff_flatten]

theorem truncatedLogMatrix_mulVec_eq_coeff {m : ℕ}
    (K : ℕ) (w0 v0 θ : ℝ) (w : Fin m → ℝ) (H : ℝ)
    (r : Fin m → ℂ) (T : Fin m → ℕ)
    (x : InterpolationMatrix.Column w0 w H → ℂ)
    (ρ : InterpolationMatrix.Row K v0 θ w H) :
    (InterpolationMatrix.truncatedLogMatrix K w0 v0 θ w H r T).mulVecLin x ρ =
      coeff (InterpolationMatrix.exponentVector ρ.2.val)
        (FormalLogTruncation.truncatedFormalJet (fun i => (ρ.1.val : ℂ) * r i) T
          (polynomialOfCoefficients
            (realWeightedSimplex (InterpolationMatrix.columnWeights w0 w) H) x)) := by
  rw [coeff_truncatedFormalJet, literalJetSubstitution_polynomialOfCoefficients]
  simpa only [exponentVector_tail, InterpolationMatrix.exponentVector_apply,
    InterpolationMatrix.linearEvaluation, InterpolationMatrix.truncatedLogMatrix] using
    InterpolationMatrix.linearEvaluation_eq_coeff K w0 v0 θ w H r
      (fun i => InterpolationMatrix.truncatedLog (T i)) x ρ

end PiExponent.FormalMatrixBridge

end

end OAI


namespace OAI

namespace PiExponent.WeightedAffineFrame
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective PiExponentSeshadri.Frames
open PiExponent.WeightedCompactification

theorem frame_nonempty_of_isoOpen_eq {X : Scheme} (M : X.Modules)
    (s : O X ⟶ M) (U : X.Opens) (h : PiExponentSeshadri.SectionOpens.isoOpen s = U) :
    Nonempty (M.restrict U.ι ≅ O U.toScheme) := by
  subst U
  exact ⟨sectionFrame s⟩

variable {R ι σ : Type} [CommRing R]

attribute [local irreducible] WeightedCompactification.lineBundle
  WeightedCompactification.affineChartMap WeightedCompactification.coordinateSection

theorem affineChart_isoOpen (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1) :
    PiExponentSeshadri.SectionOpens.isoOpen (coordinateSection (R := R) a z) =
      (affineChartMap (R := R) a z hz coordinate hcoordinate).opensRange := by
  rw [coordinateSection_isoOpen]
  apply TopologicalSpace.Opens.ext
  exact (affineChartMap_range (R := R) a z hz coordinate hcoordinate).symm

theorem affineFrame_nonempty (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1) :
    Nonempty ((lineBundle (R := R) a).sheaf.restrict
      (affineChartMap (R := R) a z hz coordinate hcoordinate).opensRange.ι ≅
        O (affineChartMap (R := R) a z hz coordinate hcoordinate).opensRange.toScheme) :=
  frame_nonempty_of_isoOpen_eq (lineBundle (R := R) a).sheaf (coordinateSection (R := R) a z)
    (affineChartMap (R := R) a z hz coordinate hcoordinate).opensRange
    (affineChart_isoOpen (R := R) a z hz coordinate hcoordinate)

end
end PiExponent.WeightedAffineFrame

end OAI


namespace OAI

namespace PiExponent.ProjectiveGlobalPolynomials
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.ModuleFlasque
open GeometrySupport ProjectiveTwistCech ProjectiveMonomialCech

variable {X : Scheme.{0}} {σ R : Type} [CommRing R] [Fintype σ]
variable {U : σ → X.Opens} {M : X.Modules} {n : ℕ}

lemma globalLaurent_closed (P : LaurentCechPresentation (K := R) U M (n : ℤ))
    (b : structureSheaf X ⟶ M) :
    ProjectiveMonomialCechHigher.differential (globalLaurent P b) = 0 := by
  rw [globalLaurent, ← P.toLaurent_differential]
  rw [globalCochain]
  erw [CechHigher.augmentation_closed]
  funext t
  exact map_zero _

theorem existsUnique_polynomial [Nonempty σ] (P : LaurentCechPresentation (K := R) U M (n : ℤ))
    (b : structureSheaf X ⟶ M) :
    ∃! p : MvPolynomial.homogeneousSubmodule σ R n,
      ∀ t, GradedH0.polynomialLaurent n p = globalLaurent P b t := by
  exact GradedH0.zeroth_cocycle_unique_homogeneous_polynomial n (globalLaurent P b)
    (fun t => P.regular 0 t _) (globalLaurent_closed P b)

omit [Fintype σ] in
lemma globalCochain_restrict (U : σ → X.Opens) (N : X.Modules)
    (b : structureSheaf X ⟶ N) (t : Fin 1 → σ) :
    globalCochain U N b t = freeOpenMap X.ringCatSheaf
      (homOfLE (iInf_le (fun j => U (t j)) 0)) ≫ representedRestriction (U (t 0)) N b := by
  change freeOpenMap X.ringCatSheaf _ ≫ _ = freeOpenMap X.ringCatSheaf _ ≫
    (freeOpenMap X.ringCatSheaf _ ≫ _)
  simp only [freeOpenMap]
  erw [← Functor.map_comp_assoc, ← Functor.map_comp, ← Functor.map_comp]
  rfl

open PiExponentSeshadri.Projective PiExponentSeshadri.Frames PiExponentSeshadri.ProjectiveChartSections
open GeometrySupport.ProjectiveCoordinateAcyclicity GeometrySupport.ProjectiveTupleCharts
open GeometrySupport.ProjectiveLaurentVertex GeometrySupport.ProjectiveGlobalPolynomialAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra
variable (L : X.Modules) (s : σ → (structureSheaf X ⟶ L)) (k : R →+* Γ(X,⊤))
    (hc : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (f : X ≅ Proj (PolyGrade R σ)) (hf : sectionsMorphism k s hc = f.hom)

lemma coordinate_globalLaurent_vertex (n : ℕ)
    (b : structureSheaf X ⟶ modulePow X L n) (t : Fin 1 → σ) :
    globalLaurent (coordinateLaurentCechPresentation L s k hc f hf n) b t =
      vertexLaurent (t 0) (n : ℤ) (coordinateChartPolynomial L s k hc f hf n (t 0) b) := by
  change coordinateTupleCoefficient L s k hc f hf n 0 t
    (globalCochain (fun i => PiExponentSeshadri.SectionOpens.isoOpen (s i)) _ b t) = _
  rw [globalCochain_restrict]
  exact coordinateTupleCoefficient_restrictVertex L s k hc f hf n 0 t _

theorem coordinate_existsUnique_polynomial [Nonempty σ] (n : ℕ)
    (b : structureSheaf X ⟶ modulePow X L n) :
    ∃! p : MvPolynomial.homogeneousSubmodule σ R n,
      ∀ i, dehomogenize i p.val = coordinateChartPolynomial L s k hc f hf n i b := by
  obtain ⟨p, hp, hu⟩ := existsUnique_polynomial
    (coordinateLaurentCechPresentation L s k hc f hf n) b
  refine ⟨p, ?_, ?_⟩
  · intro i
    apply vertexLaurent_injective i (n : ℤ)
    rw [vertexLaurent_dehomogenize]
    exact (hp (fun _ => i)).trans (coordinate_globalLaurent_vertex L s k hc f hf n b _)
  · intro q hq
    apply hu q
    intro t
    calc
      GradedH0.polynomialLaurent n q = vertexLaurent (t 0) (n : ℤ)
          (dehomogenize (t 0) q.val) := (vertexLaurent_dehomogenize (t 0) n q).symm
      _ = vertexLaurent (t 0) (n : ℤ)
          (coordinateChartPolynomial L s k hc f hf n (t 0) b) := congrArg _ (hq (t 0))
      _ = _ := (coordinate_globalLaurent_vertex L s k hc f hf n b t).symm

end
end PiExponent.ProjectiveGlobalPolynomials

namespace PiExponent.ProjectiveO1
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open ProjectiveGlobalPolynomials
attribute [local irreducible] lineBundle coordinateSection scalars sectionsMorphism
variable {R σ : Type} [CommRing R] [Fintype σ]

theorem globalSection_homogeneous_polynomial [Nonempty σ] (n : ℕ)
    (b : structureSheaf (projectiveSpace R σ) ⟶
      modulePow (projectiveSpace R σ) (lineBundle (R := R) (σ := σ)).sheaf n) :
    ∃! p : MvPolynomial.homogeneousSubmodule σ R n,
      ∀ i, dehomogenize i p.val = globalSectionChartPolynomial n i b := by
  exact coordinate_existsUnique_polynomial (X := projectiveSpace R σ) (R := R) (σ := σ)
    (lineBundle (R := R) (σ := σ)).sheaf (coordinateSection (R := R) (σ := σ))
    (scalars (R := R) (σ := σ)) (coordinateSection_cover (R := R) (σ := σ))
    (Iso.refl (projectiveSpace R σ))
    (coordinate_sectionsMorphism_identity (R := R) (σ := σ)) n b

end
end PiExponent.ProjectiveO1

end OAI


namespace OAI

namespace PiExponent.NumericalAmpleness
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry

theorem isAmple_of_uniform_curve_margin_dimension (d : ℕ) :
    ∀ {X : Scheme.{0}} [IsNoetherian X]
      (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
      (H L : LineBundle X), H.IsAmple → topologicalKrullDim X ≤ d →
      ∀ ε : ℝ, 0 < ε →
        (∀ C : IntegralCurve X,
          ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ)) → L.IsAmple := by
  induction d with
  | zero =>
    intro X _ p _ H L hH hdim ε hε hmargin
    exact isAmple_of_proper_dimension_zero p (by simpa using hdim) L
  | succ d ih =>
    have hintegral : ∀ {Y : Scheme.{0}} [IsNoetherian Y] [IsIntegral Y]
        (p : Y ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
        (H L : LineBundle Y), H.IsAmple → topologicalKrullDim Y ≤ ((d+1:ℕ):WithBot ℕ∞) →
        ∀ ε : ℝ, 0 < ε →
          (∀ C : IntegralCurve Y,
            ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ)) → L.IsAmple := by
      intro Y _ _ p _ H L hH hdim ε hε hmargin
      by_cases hsmall : topologicalKrullDim Y ≤ d
      · exact ih p H L hH hsmall ε hε hmargin
      have heq : topologicalKrullDim Y = ((d+1:ℕ):WithBot ℕ∞) := by
        apply le_antisymm hdim
        have hnot : ¬ topologicalKrullDim Y < (d:WithBot ℕ∞)+1 := by
          simpa only [ENat.WithBot.lt_add_one_iff] using hsmall
        simpa only [Nat.cast_add, Nat.cast_one] using le_of_not_gt hnot
      obtain ⟨r, i, hiClosed, hi⟩ := ample_finite_projective_embedding p H hH
      let : IsClosedImmersion i := hiClosed
      apply _root_.OAI.PiExponent.NumericalAmpleness.isAmple_of_lower_numerical_criterion_q68 p r i hi H L hH d heq _ ε hε hmargin
      intro I hI M δ hδ hM
      let : IsLocallyNoetherian I.subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
      let : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace I.subschemeι
      let : IsNoetherian I.subscheme := {}
      exact ih (I.subschemeι ≫ p) (H.pullback I.subschemeι) M
        (hH.pullback_closedImmersion H I.subschemeι) hI δ hδ hM
    intro X _ p _ H L hH hdim ε hε hmargin
    apply _root_.OAI.PiExponent.NumericalAmpleness.isAmple_of_integral_closed_restrictions_q68 p L H hH
    intro Y _ j _
    let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian j
    let : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace j
    let : IsNoetherian Y := {}
    apply hintegral (j ≫ p) (H.pullback j) (L.pullback j)
      (hH.pullback_closedImmersion H j)
      ((ProperAmpleFiniteDimension.closedImmersion_dimension_le j).trans hdim) ε hε
    exact uniform_curve_margin_restrict p L H ε hmargin j

theorem isAmple_of_uniform_curve_margin {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H L : LineBundle X) (hH : H.IsAmple) (ε : ℝ) (hε : 0 < ε)
    (hmargin : ∀ C : IntegralCurve X,
      ε * (curveDegree p H C : ℝ) ≤ (curveDegree p L C : ℝ)) : L.IsAmple := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := {}
  obtain ⟨d,hd⟩ := ProperAmpleFiniteDimension.exists_dimension_bound_of_proper_ample p H hH
  exact isAmple_of_uniform_curve_margin_dimension d p H L hH hd ε hε hmargin

end
end PiExponent.NumericalAmpleness

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.BlowupCurveMargin
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open NumericalAmpleness
variable {B X : Scheme.{0}}

theorem marginCoefficient_pos {a : ℕ} (ha : 1 < a) {σ : ℝ} (hσ : 0 < σ) :
    0 < marginCoefficient a σ := by
  apply div_pos hσ
  exact NefAmple.combination_denominator_pos (by exact_mod_cast ha) hσ

variable (d : OAI.PiExponent.InterpolationDatum)
variable {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]

end PiExponent.BlowupCurveMargin

end

end OAI


namespace OAI

noncomputable section
namespace PiExponent.IdealSectionRestriction
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.IdealModule

private theorem bijective_iff_of_square {A B C D : Type*}
    (p : A → B) (q : C → D) (a : A → C) (b : B → D)
    (ha : Function.Bijective a) (hb : Function.Bijective b)
    (h : ∀ x, b (p x) = q (a x)) : Function.Bijective p ↔ Function.Bijective q := by
  have he : b ∘ p = q ∘ a := funext h
  rw [← hb.of_comp_iff' p, he]
  exact Function.Bijective.of_comp_iff q ha

private theorem appLE_congr {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

theorem pullback_open_square {X Y X' Y' : Scheme.{0}}
    (f : Y ⟶ X) [QuasiCompact f]
    (j : X' ⟶ X) [IsOpenImmersion j]
    (k : Y' ⟶ Y) [IsOpenImmersion k]
    (f' : Y' ⟶ X') [QuasiCompact f'] (h : k ≫ f = f' ≫ j)
    (I : X.IdealSheafData) (U : X'.Opens) (V : Y'.Opens)
    (hV : k ''ᵁ V ≤ f ⁻¹ᵁ (j ''ᵁ U)) (hV' : V ≤ f' ⁻¹ᵁ U)
    (s : Γ(closedModule I, j ''ᵁ U)) :
    idealCongr (squareIdeal f j k f' h I) V
      (sectionsEquiv (I.comap f) k V
        (pullback f I (j ''ᵁ U) (k ''ᵁ V) hV s)) =
      pullback f' (I.comap j) U V hV' (sectionsEquiv I j U s) := by
  apply inclusion_injective ((I.comap j).comap f') V
  rw [idealCongr_inclusion]
  have h₁ := sectionsEquiv_inclusion (I.comap f) k V
    (pullback f I (j ''ᵁ U) (k ''ᵁ V) hV s)
  have h₂ := pullback_inclusion f I (j ''ᵁ U) (k ''ᵁ V) hV s
  have h₃ := pullback_inclusion f' (I.comap j) U V hV' (sectionsEquiv I j U s)
  have h₄ := sectionsEquiv_inclusion I j U s
  rw [Scheme.Hom.appIso_hom'] at h₁ h₄
  have hh : f.appLE (j ''ᵁ U) (k ''ᵁ V) hV ≫
      k.appLE (k ''ᵁ V) V (k.preimage_image_eq V).ge =
      j.appLE (j ''ᵁ U) U (j.preimage_image_eq U).ge ≫ f'.appLE U V hV' := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr h _ _ _ _
  exact (h₁.trans (congrArg (k.appLE (k ''ᵁ V) V (k.preimage_image_eq V).ge) h₂)).trans
    ((congrArg (fun a => a ((closedInclusion I).app (j ''ᵁ U) s)) hh).trans
      ((congrArg (f'.appLE U V hV') h₄).symm.trans h₃.symm))

theorem pullback_open_square_bijective_iff {X Y X' Y' : Scheme.{0}}
    (f : Y ⟶ X) [QuasiCompact f]
    (j : X' ⟶ X) [IsOpenImmersion j]
    (k : Y' ⟶ Y) [IsOpenImmersion k]
    (f' : Y' ⟶ X') [QuasiCompact f'] (h : k ≫ f = f' ≫ j)
    (I : X.IdealSheafData) (U : X'.Opens) (V : Y'.Opens)
    (hV : k ''ᵁ V ≤ f ⁻¹ᵁ (j ''ᵁ U)) (hV' : V ≤ f' ⁻¹ᵁ U) :
    Function.Bijective (pullback f I (j ''ᵁ U) (k ''ᵁ V) hV) ↔
      Function.Bijective (pullback f' (I.comap j) U V hV') := by
  exact bijective_iff_of_square
    (pullback f I (j ''ᵁ U) (k ''ᵁ V) hV)
    (pullback f' (I.comap j) U V hV')
    (sectionsEquiv I j U)
    (fun z => idealCongr (squareIdeal f j k f' h I) V
      (sectionsEquiv (I.comap f) k V z))
    (sectionsEquiv I j U).bijective
    ((idealCongr (squareIdeal f j k f' h I) V).bijective.comp
      (sectionsEquiv (I.comap f) k V).bijective)
    (pullback_open_square f j k f' h I U V hV hV')

theorem comap_app_bijective_iff_open_square {X Y X' Y' : Scheme.{0}}
    (f : Y ⟶ X) [QuasiCompact f]
    (j : X' ⟶ X) [IsOpenImmersion j]
    (k : Y' ⟶ Y) [IsOpenImmersion k]
    (f' : Y' ⟶ X') [QuasiCompact f'] (h : k ≫ f = f' ≫ j)
    (I : X.IdealSheafData) (U : X.Opens) (U' : X'.Opens) (V' : Y'.Opens)
    (hj : j ''ᵁ U' = U) (hk : k ''ᵁ V' = f ⁻¹ᵁ U)
    (hv : V' = f' ⁻¹ᵁ U') :
    Function.Bijective ((GeometrySupport.IdealPullbackMap.comap f I).app U) ↔
      Function.Bijective ((GeometrySupport.IdealPullbackMap.comap f' (I.comap j)).app U') := by
  subst U
  exact (pullback_bijective_iff_comap f I (j ''ᵁ U') (k ''ᵁ V') hk.le hk).symm.trans
    ((pullback_open_square_bijective_iff f j k f' h I U' V' hk.le hv.le).trans
      (pullback_bijective_iff_comap f' (I.comap j) U' V' hv.le hv))

end PiExponent.IdealSectionRestriction

end

end OAI


namespace OAI

noncomputable section

namespace PiExponent.FormalMatrixBridge

open MvPowerSeries

theorem truncatedLogMatrix_surjective_of_rational_packets {m : ℕ} {α : Type*}
    (K : ℕ) (w0 v0 θ : ℝ) (w : Fin m → ℝ) (H : ℚ)
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i)
    (V : Fin (m+1) → ℚ) (hV : ∀ i, 0 < V i)
    (hrow : ∀ i, (V i : ℝ) = InterpolationMatrix.rowWeights v0 θ w i)
    (r : Fin m → ℂ) (T : Fin m → ℕ)
    (P : α → PiExponentApprox.FramePolynomial m)
    (hdegree : ∀ a, PiExponentApprox.HasWeightedDegreeLE
      (InterpolationMatrix.columnWeights w0 w) (H : ℝ) (P a))
    (hpacket : Function.Surjective (fun a => fun j : Fin K =>
      JetGeometry.rationalCoefficientPacket V H
        (FormalLogTruncation.truncatedFormalJet (fun i => (j.val : ℂ) * r i) T (P a)))) :
    Function.Surjective
      (InterpolationMatrix.truncatedLogMatrix K w0 v0 θ w (H : ℝ) r T).mulVecLin := by
  classical
  have hrow' : (fun i => (V i : ℝ)) = InterpolationMatrix.rowWeights v0 θ w := funext hrow
  have hW : ∀ i, 0 < InterpolationMatrix.columnWeights w0 w i := by
    intro i
    exact Fin.cases hw0 hw i
  intro y
  let e := rationalJetIndexEquiv V hV H
  let z : Fin K → JetGeometry.RationalCoefficientPacket (R := ℂ) V H :=
    fun j d => y (j, ⟨(e d).val, by
      simpa only [← hrow'] using (e d).property⟩)
  obtain ⟨a, ha⟩ := hpacket z
  let x : InterpolationMatrix.Column w0 w (H : ℝ) → ℂ :=
    fun c => (P a).coeff (InterpolationMatrix.exponentVector c.val)
  refine ⟨x, ?_⟩
  funext ρ
  rw [truncatedLogMatrix_mulVec_eq_coeff]
  change coeff (InterpolationMatrix.exponentVector ρ.2.val)
    (FormalLogTruncation.truncatedFormalJet (fun i => (ρ.1.val : ℂ) * r i) T
      (polynomialOfCoefficients
        (realWeightedSimplex (InterpolationMatrix.columnWeights w0 w) (H : ℝ))
        (fun c => (P a).coeff (InterpolationMatrix.exponentVector c.val)))) = y ρ
  rw [polynomialOfCoefficients_of_weighted _ hW _ (P a) (hdegree a)]
  let b : ↥(strictWeightedSimplex (fun i => (V i : ℝ)) (H : ℝ)) :=
    ⟨ρ.2.val, by simpa only [hrow'] using ρ.2.property⟩
  have hh := congrFun (congrFun ha ρ.1) (e.symm b)
  change coeff (e.symm b).val
    (FormalLogTruncation.truncatedFormalJet (fun i => (ρ.1.val : ℂ) * r i) T (P a)) =
      z ρ.1 (e.symm b) at hh
  simpa only [e, rationalJetIndexEquiv_symm_val, b, z, Equiv.apply_symm_apply] using hh

theorem truncatedLogMatrix_surjective_of_formalLog_packets {m : ℕ} {α : Type*}
    (K : ℕ) (w0 v0 θ : ℝ) (w : Fin m → ℝ) (H : ℚ)
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i)
    (V : Fin (m+1) → ℚ) (hV : ∀ i, 0 < V i)
    (hrow : ∀ i, (V i : ℝ) = InterpolationMatrix.rowWeights v0 θ w i)
    (r : Fin m → ℂ) (T : Fin m → ℕ)
    (hT : ∀ i, V i.succ ≤ (T i : ℚ) * V 0)
    (P : α → PiExponentApprox.FramePolynomial m)
    (hdegree : ∀ a, PiExponentApprox.HasWeightedDegreeLE
      (InterpolationMatrix.columnWeights w0 w) (H : ℝ) (P a))
    (hpacket : Function.Surjective (fun a => fun j : Fin K =>
      JetGeometry.rationalCoefficientPacket V H
        (FormalLogJet.formalJet (fun i => (j.val : ℂ) * r i) (P a)))) :
    Function.Surjective
      (InterpolationMatrix.truncatedLogMatrix K w0 v0 θ w (H : ℝ) r T).mulVecLin := by
  apply truncatedLogMatrix_surjective_of_rational_packets
    K w0 v0 θ w H hw0 hw V hV hrow r T P hdegree
  exact (FormalLogTruncation.formalLog_packets_surjective_iff_truncated
    V (fun i => (hV i).le) H T hT (fun j : Fin K => fun i => (j.val : ℂ) * r i) P).mp hpacket

end PiExponent.FormalMatrixBridge

end

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleMatrixInterpolation
open AdmissibleBlowupGeometry AlgebraicGeometry CategoryTheory PiExponentSeshadri.Geometry
attribute [local irreducible] WeightedCompactification.lineBundle
  WeightedCompactification.affineChartMap
  AffineJetCoefficientInterface.Frame

theorem frame_exists_of_actual {X : Scheme} {R : Type} [CommRing R]
    (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] (A : LineBundle X)
    (h : Nonempty (A.sheaf.restrict j.opensRange.ι ≅
      structureSheaf j.opensRange.toScheme)) :
    Nonempty (AffineJetCoefficientInterface.Frame j A) := by
  unfold AffineJetCoefficientInterface.Frame
  exact h

theorem monomialFrame_exists {R ι σ : Type} [CommRing R]
    (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1) :
    Nonempty (AffineJetCoefficientInterface.Frame
      (WeightedCompactification.affineChartMap (R := R) a z hz coordinate hcoordinate)
      (WeightedCompactification.lineBundle (R := R) a)) := by
  exact frame_exists_of_actual
    (X := Proj (WeightedCompactification.imageGrade (R := R) a))
    (R := MvPolynomial ι R)
    (WeightedCompactification.affineChartMap (R := R) a z hz coordinate hcoordinate)
    (WeightedCompactification.lineBundle (R := R) a)
    (WeightedAffineFrame.affineFrame_nonempty (R := R) a z hz coordinate hcoordinate)

theorem actualFrame_exists  (d : OAI.PiExponent.InterpolationDatum) :
    Nonempty (AffineJetCoefficientInterface.Frame (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d)) := by
  exact monomialFrame_exists (R := ℂ)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exponents d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.constantIndex d)
    ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents_constant d.curveDegreeWeights_pos)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.coordinateIndex d) ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents_coordinate d.curveDegreeWeights_pos)
end PiExponent.AdmissibleMatrixInterpolation

end

end OAI


namespace OAI

noncomputable section
namespace PiExponent.ProjectiveSectionExtension
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open PiExponent.GeometrySupport
variable {X Y : Scheme.{0}}

theorem eventual_projective_homogeneous_extension
    {R σ : Type} [CommRing R] [IsNoetherianRing R] [Fintype σ] [Nonempty σ]
    (f : X ⟶ ProjectiveO1.projectiveSpace R σ) [IsClosedImmersion f] :
    ∃ N, ∀ n, N ≤ n →
      ∀ t : GlobalSections X (modulePow X
        ((ProjectiveO1.lineBundle (R := R) (σ := σ)).pullback f).sheaf n),
      ∃ s : GlobalSections (ProjectiveO1.projectiveSpace R σ)
          (modulePow _ (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf n),
        ∃ p : MvPolynomial.homogeneousSubmodule σ R n,
          pullbackPowerSection (ProjectiveO1.lineBundle (R := R) (σ := σ)) f n s = t ∧
          ∀ i, PiExponentSeshadri.Projective.dehomogenize i p.val =
            ProjectiveO1.globalSectionChartPolynomial n i s := by
  obtain ⟨N, hN⟩ := _root_.OAI.PiExponent.ProjectiveSectionExtension.eventual_projective_pullbackPowerSection_surjective_q68 f
  refine ⟨N, fun n hn t => ?_⟩
  obtain ⟨s, hs⟩ := hN n hn t
  obtain ⟨p, hp, _⟩ := ProjectiveO1.globalSection_homogeneous_polynomial n s
  exact ⟨s, p, hs, hp⟩

end PiExponent.ProjectiveSectionExtension
end

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleBlowupGeometry
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry NumericalAmpleness
variable (d : OAI.PiExponent.InterpolationDatum)

theorem ampleExponent_gt_one : 1 < _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.ampleExponent d := (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exists_ampleExponent d).choose_spec.1

theorem uniformMargin_pos : 0 < _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.uniformMargin d :=
  BlowupCurveMargin.marginCoefficient_pos (ampleExponent_gt_one d) d.sigma_pos

theorem uniform_curve_margin_of_affine_curve_data
    (hdata : ∀ C : IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d),
      (¬ ∃ x : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d, Set.range (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) ⊆ ({x} : Set _)) →
      (∃ c : C.scheme, (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) c ∈ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d).opensRange) →
      Nonempty (_root_.OAI.PiExponent.AdmissibleBlowupMargin.General.AffineCurveDegreeData d C)) :
    ∀ C : IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d),
      _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.uniformMargin d * (curveDegree (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.H d) C : ℝ) ≤
        (curveDegree (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.interpolationBundle d) C : ℝ) :=
  AdmissibleBlowupMargin.uniform_margin_of_affine_curve_data d (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.ampleExponent d)
    (ampleExponent_gt_one d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.H_ample d) hdata

end PiExponent.AdmissibleBlowupGeometry

end

end OAI


namespace OAI

noncomputable section
namespace PiExponent.CanonicalRecoveryProperties
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open GeometrySupport

theorem ordinary_iff_comap {X Y : Scheme.{0}} (f : Y ⟶ X) [QuasiCompact f]
    (I : X.IdealSheafData) (E : LineBundle Y)
    (ι : E.sheaf ⟶ structureSheaf Y) (hE : PresentsPullbackIdeal I f E ι)
    (n : ℕ) (U : X.Opens) :
    OrdinaryBijective f I E ι hE n U ↔ ComapBijective f (I^n) U := by
  have hb := ConcreteCategory.bijective_of_isIso
    ((PresentedIdealIso.powerIso I f E ι hE n).inv.app (f ⁻¹ᵁ U))
  change Function.Bijective
    (((PresentedIdealIso.powerIso I f E ι hE n).inv.app (f ⁻¹ᵁ U)) ∘
      ((IdealPullbackMap.comap f (I^n)).app U)) ↔ _
  exact hb.of_comp_iff' _

theorem comap_open_square {X Y X' Y' : Scheme.{0}}
    (f : Y ⟶ X) [QuasiCompact f]
    (j : X' ⟶ X) [IsOpenImmersion j]
    (k : Y' ⟶ Y) [IsOpenImmersion k]
    (f' : Y' ⟶ X') [QuasiCompact f'] (h : k ≫ f = f' ≫ j)
    (I : X.IdealSheafData) (U : X.Opens) (U' : X'.Opens) (V' : Y'.Opens)
    (hj : j ''ᵁ U' = U) (hk : k ''ᵁ V' = f ⁻¹ᵁ U)
    (hv : V' = f' ⁻¹ᵁ U') :
    ComapBijective f I U ↔ ComapBijective f' (I.comap j) U' :=
  IdealSectionRestriction.comap_app_bijective_iff_open_square f j k f' h I U U' V' hj hk hv

end PiExponent.CanonicalRecoveryProperties

end

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

variable {restrictedBase : ℕ}

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleMatrixInterpolation
open Filter
open PiNormality.RestrictedComparison AdmissibleBlowupGeometry
variable {ν : ℝ} (d : FixedData restrictedBase ν)

theorem degreeWeights_eq_matrix (i : Fin (d.m+1)) :
    (d.interpolationDatum.curveDegreeWeights i : ℝ) =
      InterpolationMatrix.columnWeights d.w0
        (MatrixArithmetic.logWeights (finiteDenominators d)) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [InterpolationDatum.curveDegreeWeights_succ,
      PiNormality.RestrictedParameters.Data.interpolationDatum, d.cast_rationalWeight,
      InterpolationMatrix.columnWeights, Fin.cases_succ,
      logWeights_eq]

theorem jetWeights_eq_matrix (i : Fin (d.m+1)) :
    (d.interpolationDatum.curveJetWeights i : ℝ) =
      InterpolationMatrix.rowWeights d.v0 d.base.theta
        (MatrixArithmetic.logWeights (finiteDenominators d)) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [InterpolationDatum.curveJetWeights_succ, Rat.cast_div,
      PiNormality.RestrictedParameters.Data.interpolationDatum, d.cast_rationalWeight,
      InterpolationMatrix.rowWeights, Fin.cases_succ,
      logWeights_eq]

theorem actual_truncation_weight_bound (i : Fin d.m) :
    d.interpolationDatum.curveJetWeights i.succ ≤
      (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℚ) *
        d.interpolationDatum.curveJetWeights 0 := by
  have hw : 0 < MatrixArithmetic.logWeights (finiteDenominators d) i := by
    rw [logWeights_eq]
    exact zero_lt_one.trans_le (d.x_one_le _)
  have hF : 1 / (d.base.theta : ℝ) < d.F0 :=
    (div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 2) d.base.theta_pos).trans d.F0_large
  have hceil := Nat.le_ceil
    (d.F0 * MatrixArithmetic.logWeights (finiteDenominators d) i / (d.v0 : ℝ))
  have hbound : MatrixArithmetic.logWeights (finiteDenominators d) i / (d.base.theta : ℝ) ≤
      (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℝ) *
        (d.v0 : ℝ) := by
    calc
      _ = (1 / (d.base.theta : ℝ)) *
          MatrixArithmetic.logWeights (finiteDenominators d) i := by ring
      _ ≤ d.F0 * MatrixArithmetic.logWeights (finiteDenominators d) i :=
        mul_le_mul_of_nonneg_right hF.le hw.le
      _ ≤ _ := (div_le_iff₀ d.v0_pos).mp hceil
  have hcast : (d.interpolationDatum.curveJetWeights i.succ : ℝ) ≤
      (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℝ) *
        (d.interpolationDatum.curveJetWeights 0 : ℝ) := by
    change ((d.rationalWeight (i.val + 1) / d.base.theta : ℚ) : ℝ) ≤
      (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℝ) * (d.v0 : ℝ)
    simpa only [Rat.cast_div, d.cast_rationalWeight, logWeights_eq] using hbound
  exact_mod_cast hcast

theorem matrix_degree_of_supportBound (H : ℝ) (P : PiExponentApprox.FramePolynomial d.m)
    (hP : WeightedSliceDegree.SupportBound (fun i => (d.interpolationDatum.curveDegreeWeights i : ℝ)) H P) :
    PiExponentApprox.HasWeightedDegreeLE
      (InterpolationMatrix.columnWeights d.w0
        (MatrixArithmetic.logWeights (finiteDenominators d))) H P := by
  intro a ha
  have h := hP a ha
  have hw : (fun i => (d.interpolationDatum.curveDegreeWeights i : ℝ)) =
      InterpolationMatrix.columnWeights d.w0
        (MatrixArithmetic.logWeights (finiteDenominators d)) :=
    funext (degreeWeights_eq_matrix d)
  rw [hw] at h
  change Finsupp.weight (σ := Fin (d.m+1))
    (InterpolationMatrix.columnWeights d.w0 (MatrixArithmetic.logWeights (finiteDenominators d))) a ≤ H at h
  rw [Finsupp.weight_eq_sum] at h
  simpa only [PiExponentApprox.monomialWeight, nsmul_eq_mul] using h

theorem actualMatrix_surjective_of_formalPackets {α : Type*} (H : ℚ)
    (P : α → PiExponentApprox.FramePolynomial d.m)
    (hdegree : ∀ a, WeightedSliceDegree.SupportBound
      (fun i => (d.interpolationDatum.curveDegreeWeights i : ℝ)) (H : ℝ) (P a))
    (hpacket : Function.Surjective (fun a => fun j : Fin d.K =>
      JetGeometry.rationalCoefficientPacket d.interpolationDatum.curveJetWeights H
        (FormalLogJet.formalJet (d.curveCenters j) (P a)))) :
    Function.Surjective (actualMatrix d (H : ℝ)).mulVecLin := by
  apply FormalMatrixBridge.truncatedLogMatrix_surjective_of_formalLog_packets
    d.K d.w0 d.v0 d.base.theta
    (MatrixArithmetic.logWeights (finiteDenominators d)) H
    d.w0_pos (fun i => ?_) d.interpolationDatum.curveJetWeights d.interpolationDatum.curveJetWeights_pos
    (jetWeights_eq_matrix d)
    (MatrixArithmetic.rationalCenters (finiteNumerators d) (finiteDenominators d))
    (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0)
    (actual_truncation_weight_bound d) P
    (fun a => matrix_degree_of_supportBound d _ _ (hdegree a)) hpacket
  rw [logWeights_eq]
  exact zero_lt_one.trans_le (d.x_one_le _)

section Geometry
variable (d : InterpolationDatum)

theorem packetMap_surjective_of_family {α : Type*} (n : ℕ)
    (P : α → PiExponentApprox.FramePolynomial d.m)
    (hdegree : ∀ a, WeightedSliceDegree.SupportBound
      (fun i => (d.curveDegreeWeights i : ℝ)) ((n : ℝ) * (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius) (P a))
    (hpacket : Function.Surjective (fun a => fun j : Fin d.K =>
      JetGeometry.rationalCoefficientPacket d.curveJetWeights
        ((n : ℚ) * (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius) (FormalLogJet.formalJet (d.curveCenters j) (P a)))) :
    Function.Surjective (_root_.OAI.PiExponent.AdmissibleMatrixInterpolation.General.packetMap d n) := by
  intro y
  obtain ⟨a,ha⟩ := hpacket y
  exact ⟨⟨P a,hdegree a⟩,ha⟩

end Geometry

theorem actualMatrix_surjective_of_packetMap (n : ℕ)
    (hpacket : Function.Surjective (_root_.OAI.PiExponent.AdmissibleMatrixInterpolation.General.packetMap d.interpolationDatum n)) :
    Function.Surjective (actualMatrix d ((n : ℝ) * (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d.interpolationDatum).radius)).mulVecLin := by
  have h := actualMatrix_surjective_of_formalPackets d
    ((n : ℚ) * (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d.interpolationDatum).radius) (fun P : _root_.OAI.PiExponent.AdmissibleMatrixInterpolation.General.WeightedPolynomials d.interpolationDatum n => P.val)
    (fun P => by simpa only [Rat.cast_mul, Rat.cast_natCast] using P.property) hpacket
  have hc : (((n : ℚ) * (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d.interpolationDatum).radius : ℚ) : ℝ) =
      (n : ℝ) * (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d.interpolationDatum).radius := by push_cast; rfl
  exact hc ▸ h

theorem cofinal_actualMatrix_of_eventual_packets
    (hpacket : ∀ᶠ n : ℕ in atTop, Function.Surjective (_root_.OAI.PiExponent.AdmissibleMatrixInterpolation.General.packetMap d.interpolationDatum n))
    (L : ℝ) : ∃ H : ℝ, L ≤ H ∧ Function.Surjective (actualMatrix d H).mulVecLin := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hpacket
  let n := max N (Nat.ceil (L / ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d.interpolationDatum).radius : ℝ)))
  have hR : (0 : ℝ) < (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d.interpolationDatum).radius := by exact_mod_cast (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d.interpolationDatum).radius_pos
  have hL : L ≤ (n : ℝ) * (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d.interpolationDatum).radius := by
    apply (div_le_iff₀ hR).mp
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right N
      (Nat.ceil (L / ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d.interpolationDatum).radius : ℝ)))))
  exact ⟨(n : ℝ) * (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d.interpolationDatum).radius, hL,
    actualMatrix_surjective_of_packetMap d n (hN n (le_max_left _ _))⟩

theorem globalInterpolation_of_eventual_packets
    (hpacket : ∀ ν : ℝ, 1 < ν → ∀ d : FixedData restrictedBase ν,
      ∀ᶠ n : ℕ in atTop, Function.Surjective (_root_.OAI.PiExponent.AdmissibleMatrixInterpolation.General.packetMap d.interpolationDatum n)) :
    GlobalInterpolationStatement restrictedBase := by
  intro ν hν d L
  exact cofinal_actualMatrix_of_eventual_packets d (hpacket ν hν d) L

end PiExponent.AdmissibleMatrixInterpolation

end

end OAI


namespace OAI

namespace PiExponent.ProjectiveSectionInterface
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open PiExponent.AffineJetCoefficientInterface

variable {X Y : Scheme.{0}}

theorem sectionHom_injective (L : LineBundle X) (n : ℕ) :
    Function.Injective (sectionHom L n) := fun _ _ h => h

attribute [local irreducible] AffineJetCoefficientInterface.Frame
  AffineJetCoefficientInterface.Sections

theorem eventual_homogeneous_extension
    {R σ : Type} [CommRing R] [IsNoetherianRing R] [Fintype σ] [Nonempty σ]
    (f : X ⟶ ProjectiveO1.projectiveSpace R σ) [IsClosedImmersion f] :
    ∃ N, ∀ n, N ≤ n →
      ∀ s : Sections ((ProjectiveO1.lineBundle (R := R) (σ := σ)).pullback f) n,
      ∃ t : Sections (ProjectiveO1.lineBundle (R := R) (σ := σ)) n,
      ∃ p : MvPolynomial.homogeneousSubmodule σ R n,
        pullback (ProjectiveO1.lineBundle (R := R) (σ := σ)) f n t = s ∧
        ∀ z, PiExponentSeshadri.Projective.dehomogenize z p.val =
          ProjectiveO1.globalSectionChartPolynomial n z
            (sectionHom (ProjectiveO1.lineBundle (R := R) (σ := σ)) n t) := by
  obtain ⟨N, hN⟩ := ProjectiveSectionExtension.eventual_projective_homogeneous_extension f
  refine ⟨N, fun n hn s => ?_⟩
  obtain ⟨t, p, ht, hp⟩ := hN n hn
    (sectionHom ((ProjectiveO1.lineBundle (R := R) (σ := σ)).pullback f) n s)
  refine ⟨ofSectionHom (ProjectiveO1.lineBundle (R := R) (σ := σ)) n t, p, ?_, ?_⟩
  · apply sectionHom_injective ((ProjectiveO1.lineBundle (R := R) (σ := σ)).pullback f) n
    rw [sectionHom_pullback, sectionHom_ofSectionHom, ht]
  · simpa only [sectionHom_ofSectionHom] using hp

end
end PiExponent.ProjectiveSectionInterface

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleBlowupMargin
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AdmissibleBlowupGeometry CurveNormalizationModel
variable (d : OAI.PiExponent.InterpolationDatum)

theorem affineCurveDegreeData (C : NumericalAmpleness.IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d))
    (hn : ¬ ∃ x : _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactification d, Set.range (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) ⊆ {x})
    (hm : ∃ c : C.scheme, (C.embedding ≫ _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.projection d) c ∈ (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d).opensRange) :
    Nonempty (_root_.OAI.PiExponent.AdmissibleBlowupMargin.General.AffineCurveDegreeData d C) := by
  obtain ⟨r⟩ := AdmissibleCurveModel.existsModelData d C hn hm
  exact ⟨_root_.OAI.PiExponent.AdmissibleCurveModel.General.degreeData d C r⟩

end PiExponent.AdmissibleBlowupMargin

namespace PiExponent.AdmissibleBlowupGeometry
open AlgebraicGeometry
variable (d : OAI.PiExponent.InterpolationDatum)

theorem uniform_curve_margin :
    ∀ C : NumericalAmpleness.IntegralCurve (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.blowup d),
      _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.uniformMargin d * (NumericalAmpleness.curveDegree (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.H d) C : ℝ) ≤
        (NumericalAmpleness.curveDegree (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.interpolationBundle d) C : ℝ) :=
  uniform_curve_margin_of_affine_curve_data d (AdmissibleBlowupMargin.affineCurveDegreeData d)

end PiExponent.AdmissibleBlowupGeometry

end

end OAI


namespace OAI

noncomputable section
namespace PiExponent.GlobalReesRecoveryComparison
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry PiExponentSeshadri.IdealModule
open GeometrySupport CanonicalRecoveryProperties

attribute [local irreducible] PiExponentSeshadri.BlowupGluing.affineRestrictionIso
  PiExponentSeshadri.ReesGrading.affineBlowup PiExponentSeshadri.ReesGrading.projection
  IdealPullbackMap.map IdealPullbackMap.comap

theorem comap_app_bijective_iff_affine_raw {X : Scheme.{0}} [IsLocallyNoetherian X]
    (I J : X.IdealSheafData) (U : X.affineOpens) :
    ComapBijective (PiExponentSeshadri.BlowupGluing.projection I) J U.1 ↔
      ComapBijective (PiExponentSeshadri.ReesGrading.projection
        (PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U))
        (J.comap (PiExponentSeshadri.BlowupGluing.baseChart U)) ⊤ :=
  CanonicalRecoveryProperties.comap_open_square
    (PiExponentSeshadri.BlowupGluing.projection I)
    (PiExponentSeshadri.BlowupGluing.baseChart U)
    (PiExponentSeshadri.BlowupGluing.totalChart I U)
    (PiExponentSeshadri.ReesGrading.projection
      (PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U))
    (PiExponentSeshadri.BlowupGluing.totalChart_projection I U) J U.1 ⊤ ⊤
    (by simp only [Scheme.Hom.image_top_eq_opensRange,
      PiExponentSeshadri.BlowupGluing.baseChart_opensRange])
    (by simp only [Scheme.Hom.image_top_eq_opensRange,
      PiExponentSeshadri.BlowupGluing.totalChart_opensRange])
    (by simp)

theorem comap_app_bijective_iff_affine {X : Scheme.{0}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (U : X.affineOpens) (n : ℕ) :
    ComapBijective (PiExponentSeshadri.BlowupGluing.projection I) (I^n) U.1 ↔
      ComapBijective (PiExponentSeshadri.ReesGrading.projection
        (PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U))
        (PiExponentSeshadri.IdealPullback.specIdeal
          ((PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U)^n)) ⊤ := by
  have hh := comap_app_bijective_iff_affine_raw I (I^n) U
  have he : (I^n).comap (PiExponentSeshadri.BlowupGluing.baseChart U) =
      PiExponentSeshadri.IdealPullback.specIdeal
        ((PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U)^n) := by
    rw [PiExponentSeshadri.IdealPullback.comap_pow,
      PiExponentSeshadri.BlowupGluing.center_comap_baseChart,
      PiExponentSeshadri.IdealPullback.specIdeal_pow]
  exact hh.trans (iff_of_eq (congrArg (fun J => ComapBijective
    (PiExponentSeshadri.ReesGrading.projection
      (PiExponentSeshadri.BlowupGluing.affineCenterIdeal I U)) J ⊤) he))

end PiExponent.GlobalReesRecoveryComparison

end

end OAI


namespace OAI

noncomputable section
namespace PiExponent.ProjectiveCoefficientBound
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open PiExponent.AffineJetCoefficientInterface PiExponent.WeightedSliceDegree

variable {X : Scheme.{0}} {K ι σ : Type} [Field K] [Fintype σ] [Nonempty σ]

theorem eventual_of_homogeneous
    (f : X ⟶ ProjectiveO1.projectiveSpace K σ) [IsClosedImmersion f]
    (φ : Spec (CommRingCat.of (MvPolynomial ι K)) ⟶ X) [IsOpenImmersion φ]
    (ρ : ι → ℝ) (B : ℝ) (h : HomogeneousPullbackBound f φ ρ B) :
    EventualBound φ ((ProjectiveO1.lineBundle (R := K) (σ := σ)).pullback f) ρ B := by
  obtain ⟨N, hN⟩ := ProjectiveSectionInterface.eventual_homogeneous_extension f
  refine ⟨N, fun n hn e s => ?_⟩
  obtain ⟨t, p, ht, hp⟩ := hN n hn s
  rw [← ht]
  exact h n e t p hp

end PiExponent.ProjectiveCoefficientBound
end

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleBlowupGeometry
variable (d : OAI.PiExponent.InterpolationDatum)

theorem interpolationBundle_ample : (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.interpolationBundle d).IsAmple :=
  NumericalAmpleness.isAmple_of_uniform_curve_margin (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.structureMap d)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.H d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.interpolationBundle d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.H_ample d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.uniformMargin d)
    (uniformMargin_pos d) (uniform_curve_margin d)

end PiExponent.AdmissibleBlowupGeometry

end

end OAI


namespace OAI

noncomputable section
namespace PiExponent.GlobalReesRecoveryComparison
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.BlowupGluing
open CanonicalRecoveryProperties

theorem eventually_ordinaryMap_app_bijective {X : Scheme.{0}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (U : X.affineOpens) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      OrdinaryBijective (projection I) I (exceptionalLineBundle I)
        (exceptionalInclusion I) (exceptional_presents I) n U.1 := by
  let : IsAffine U.1.toScheme := U.2
  let : IsNoetherianRing Γ(U.1.toScheme,⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top U.1.toScheme⟩
  obtain ⟨N,hN⟩ := _root_.OAI.PiExponent.AffineReesCanonicalRecovery.eventually_comap_bijective_q68 (affineCenterIdeal I U)
  exact ⟨N, fun n hn => (ordinary_iff_comap (projection I) I
    (exceptionalLineBundle I) (exceptionalInclusion I) (exceptional_presents I) n U.1).mpr
      ((comap_app_bijective_iff_affine I U n).mpr (hN n hn))⟩

end PiExponent.GlobalReesRecoveryComparison

end

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.WeightedGlobalSectionBound
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry
open PiExponent.WeightedCompactification PiExponent.WeightedSliceDegree
open PiExponent.AffineJetCoefficientInterface PiExponent.ProjectiveCoefficientBound
variable {K ι σ : Type} [Field K] [Fintype σ]
attribute [local irreducible] Frame Sections AffineJetCoefficientInterface.coefficient
  LineBundle.pullback EventualBound ProjectiveO1.lineBundle
  WeightedCompactification.affineChartMap
  _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane

set_option maxHeartbeats 640000 in
theorem eventual_supportBound (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1)
    (ρ : ι → ℝ) (B : ℝ) (ha : ∀ j, Finsupp.weight ρ (a j) ≤ B) :
    EventualBound (affineChartMap (R := K) a z hz coordinate hcoordinate)
      (lineBundle (R := K) a) ρ B := by
  let : Nonempty σ := ⟨z⟩
  apply eventual_of_homogeneous (X := Proj (imageGrade (R := K) a))
    (K := K) (ι := ι) (σ := σ) (projectiveMonomialMap (R := K) a)
    (affineChartMap (R := K) a z hz coordinate hcoordinate) ρ B
  intro n e t p hp
  exact WeightedPullbackDegree.pullback_supportBound (K := K) (ι := ι) (σ := σ)
    a z hz coordinate hcoordinate ρ B ha n e t p (hp z)

theorem eventual_admissible_supportBound (d : OAI.PiExponent.InterpolationDatum) :
    EventualBound (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d)
      (fun i => (d.curveDegreeWeights i : ℝ)) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius := by
  unfold _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane
  exact eventual_supportBound (K := ℂ) (ι := Fin (d.m+1))
    (σ := _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.Index d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.exponents d)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.constantIndex d)
    ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents_constant d.curveDegreeWeights_pos)
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.coordinateIndex d)
    ((_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).exponents_coordinate d.curveDegreeWeights_pos)
    (fun i => (d.curveDegreeWeights i : ℝ)) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.scale d).radius
    (WeightedHomogeneousSubstitution.admissible_exponent_budget d)

end PiExponent.WeightedGlobalSectionBound
end

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

namespace PiExponent.AdmissibleJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.AdmissibleBlowupGeometry PiExponent.BlowupJetSurjectivity
attribute [local irreducible] _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal
  _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane
variable (d : OAI.PiExponent.InterpolationDatum)

theorem blowupBundle_ample :
    (blowupBundle (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d)).IsAmple := by
  apply PiExponent.AmpleIso.isAmple_of_sheaf_iso (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.interpolationBundle d)
    (blowupBundle (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d))
    (moduleTensorComm (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.A d).sheaf (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.J d).sheaf)
  exact interpolationBundle_ample d

end
end PiExponent.AdmissibleJetSurjectivity

end OAI


namespace OAI

namespace PiExponent.BlowupJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}} {R : Type} [CommRing R] [IsNoetherianRing R]

theorem eventual_blowup_jetRestriction_surjective
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p]
    (I : X.IdealSheafData) (A : LineBundle X)
    (hample : LineBundle.IsAmple _ (blowupBundle I A)) :
    ∃ N, ∀ n, N ≤ n → Function.Surjective (jetRestriction I A n) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  exact _root_.OAI.PiExponent.BlowupJetSurjectivity.eventual_blowup_jetRestriction_surjective_of_affine_recovery_q68 p I A hample
    (fun U => GlobalReesRecoveryComparison.eventually_ordinaryMap_app_bijective I U)

end
end PiExponent.BlowupJetSurjectivity

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

namespace PiExponent.AdmissibleJetSurjectivity
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open PiExponent.AdmissibleBlowupGeometry PiExponent.BlowupJetSurjectivity
attribute [local irreducible] _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal
  _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane
variable (d : OAI.PiExponent.InterpolationDatum)

theorem eventual_jetRestriction_surjective :
    ∃ N, ∀ n, N ≤ n → Function.Surjective
      (jetRestriction (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d) n) := by
  exact eventual_blowup_jetRestriction_surjective
    (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.compactificationStructureMap d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d) (blowupBundle_ample d)

theorem eventually_jetRestriction_surjective :
    ∀ᶠ n in Filter.atTop, Function.Surjective
      (jetRestriction (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d) n) := by
  obtain ⟨N,hN⟩ := eventual_jetRestriction_surjective d
  exact Filter.eventually_atTop.mpr ⟨N,hN⟩

end
end PiExponent.AdmissibleJetSurjectivity

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

variable {restrictedBase : ℕ}

namespace OAI

noncomputable section
namespace PiExponent.AdmissibleMatrixInterpolation
open AlgebraicGeometry CategoryTheory Filter
open PiExponentSeshadri.Geometry
open PiNormality.RestrictedComparison AdmissibleBlowupGeometry AdmissibleJetPackets
attribute [local irreducible] WeightedCompactification.lineBundle
  WeightedCompactification.affineChartMap
  AffineJetCoefficientInterface.Frame AffineJetCoefficientInterface.Sections
  AffineJetCoefficientInterface.coefficient
variable (d : InterpolationDatum)

theorem eventual_packets_of_eventual_jetRestriction
    (hjet : ∀ᶠ n : ℕ in atTop, Function.Surjective
      (BlowupJetSurjectivity.jetRestriction (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d) n)) :
    ∀ᶠ n : ℕ in atTop, Function.Surjective (_root_.OAI.PiExponent.AdmissibleMatrixInterpolation.General.packetMap d n) := by
  obtain ⟨N,hN⟩ := WeightedGlobalSectionBound.eventual_admissible_supportBound d
  obtain ⟨e⟩ := actualFrame_exists d
  filter_upwards [hjet, eventually_ge_atTop N] with n hn hnN
  apply packetMap_surjective_of_family d n (_root_.OAI.PiExponent.AdmissibleJetPackets.General.sectionPolynomial d n e)
  · intro s
    exact hN n hnN e s
  · exact formalPackets_surjective_of_jetRestriction d n e hn

theorem globalInterpolation_of_eventual_jetRestriction
    (hjet : ∀ ν : ℝ, 1 < ν → ∀ d : FixedData restrictedBase ν,
      ∀ᶠ n : ℕ in atTop, Function.Surjective
        (BlowupJetSurjectivity.jetRestriction (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.centerIdeal d.interpolationDatum) (_root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane d.interpolationDatum) n)) :
    GlobalInterpolationStatement restrictedBase := by
  apply globalInterpolation_of_eventual_packets
  intro ν hν d
  exact eventual_packets_of_eventual_jetRestriction d.interpolationDatum (hjet ν hν d)

theorem _root_.PiBaseBProof.OAI_PiExponent_AdmissibleMatrixInterpolation_globalInterpolation : GlobalInterpolationStatement restrictedBase := by
  apply globalInterpolation_of_eventual_jetRestriction
  intro ν _ d
  exact AdmissibleJetSurjectivity.eventually_jetRestriction_surjective d.interpolationDatum

end PiExponent.AdmissibleMatrixInterpolation

end

end OAI

theorem solution : type_of% @PiBaseBProof.OAI_PiExponent_AdmissibleMatrixInterpolation_globalInterpolation := @PiBaseBProof.OAI_PiExponent_AdmissibleMatrixInterpolation_globalInterpolation
