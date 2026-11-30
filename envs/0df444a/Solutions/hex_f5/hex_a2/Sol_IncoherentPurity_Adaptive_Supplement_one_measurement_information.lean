-- Prove2me | solution 1 for IncoherentPurity.Adaptive.Supplement.one_measurement_information
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:13:59.515058+00:00
-- url     : https://prove2.me/submissions/138bff69-5e91-4a8c-8948-c66d588996f7

import Definitions.hex_e1.hex_35.Def_IncoherentPurity_Adaptive_Supplement_Spike
import Theorems.hex_cb.hex_00.Thm_IncoherentPurity_Adaptive_haar_moments

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open IncoherentPurity.Adaptive IncoherentPurity.Adaptive.Supplement
open scoped ComplexOrder

variable {d : ℕ}

def aux_ha_col (hd : 0 < d) (U : Unitary d) : Fin d → ℂ := fun i => U.val i ⟨0, hd⟩

lemma aux_ha_col_cont (hd : 0 < d) : Continuous (aux_ha_col hd) :=
  continuous_pi fun i => continuous_subtype_val.matrix_elem i _

lemma aux_ha_pureHaar (hd : 0 < d) (H : HaarBasis d) :
    pureHaar H = H.law.map (aux_ha_col hd) := by
  simp [pureHaar, hd]; rfl

lemma aux_ha_prob (hd : 0 < d) (H : HaarBasis d) : IsProbabilityMeasure (pureHaar H) := by
  have := H.probability
  rw [aux_ha_pureHaar hd H]
  exact Measure.isProbabilityMeasure_map (aux_ha_col_cont hd).measurable.aemeasurable

lemma aux_ha_integrable (hd : 0 < d) (H : HaarBasis d) {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    (F : (Fin d → ℂ) → E) (hF : Continuous F) : Integrable F (pureHaar H) := by
  have := H.probability
  rw [aux_ha_pureHaar hd H,
    integrable_map_measure hF.aestronglyMeasurable (aux_ha_col_cont hd).measurable.aemeasurable]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin d → ℂ) 1).exists_bound_of_continuousOn
    hF.continuousOn
  refine Integrable.of_bound ((hF.comp (aux_ha_col_cont hd)).aestronglyMeasurable) C
    (Filter.Eventually.of_forall fun U => ?_)
  apply hC
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun i => entry_norm_bound_of_unitary U.2 _ _

/-- Haar moments in matching form (from the platform theorem `haar_moments`). -/
lemma aux_ha_mom (hd : 0 < d) (H : HaarBasis d) {r : ℕ} (X Y : Fin r → Fin d) :
    ∫ v, ∏ k, (v (X k) * star (v (Y k))) ∂pureHaar H =
      (∑ π : Equiv.Perm (Fin r), if X ∘ π = Y then (1 : ℂ) else 0) /
        ∏ j : Fin r, ((d : ℂ) + j) := by
  classical
  have h := congrFun (congrFun (haar_moments hd H r).2 X) Y
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul] at h
  have e : ∫ v, ∏ k, (v (X k) * star (v (Y k))) ∂pureHaar H =
      ∫ v, tensorPower (outer v) r X Y ∂pureHaar H := rfl
  rw [e, h]
  have hs : ∀ π : Equiv.Perm (Fin r), permutationOp d r π X Y = if X ∘ π = Y then 1 else 0 := by
    intro π
    unfold permutationOp
    have hiff : X = Y ∘ π.symm ↔ X ∘ π = Y := by
      constructor
      · rintro rfl; funext k; simp
      · rintro rfl; funext k; simp
    by_cases h1 : X ∘ π = Y
    · rw [if_pos (hiff.mpr h1), if_pos h1]
    · rw [if_neg (fun h' => h1 (hiff.mp h')), if_neg h1]
  simp only [hs]
  push_cast
  ring

lemma aux_ha_mom1 (hd : 0 < d) (H : HaarBasis d) (x y : Fin d) :
    ∫ v, v x * star (v y) ∂pureHaar H = (if x = y then (1 : ℂ) else 0) / d := by
  have := aux_ha_mom hd H (r := 1) ![x] ![y]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at this
  rw [this, Fintype.sum_unique]
  congr 1
  · simp [funext_iff]
  · simp

lemma aux_ha_mom2 (hd : 0 < d) (H : HaarBasis d) (x0 x1 y0 y1 : Fin d) :
    ∫ v, v x0 * star (v y0) * (v x1 * star (v y1)) ∂pureHaar H =
      ((if x0 = y0 ∧ x1 = y1 then (1 : ℂ) else 0) + (if x1 = y0 ∧ x0 = y1 then (1 : ℂ) else 0)) /
        ((d : ℂ) * (d + 1)) := by
  have := aux_ha_mom hd H (r := 2) ![x0, x1] ![y0, y1]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [this]
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_singleton]
  congr 1
  · simp [funext_iff, Fin.forall_fin_succ]
  · simp

def aux_ha_qf (ρ : Op d) (v : Fin d → ℂ) : ℂ := ∑ a, ∑ b, ρ a b * (v b * star (v a))

lemma aux_ha_int_sum (hd : 0 < d) (H : HaarBasis d) (F : Fin d → (Fin d → ℂ) → ℂ)
    (hF : ∀ a, Continuous (F a)) :
    ∫ v, ∑ a, F a v ∂pureHaar H = ∑ a, ∫ v, F a v ∂pureHaar H :=
  integral_finsetSum _ (fun a _ => aux_ha_integrable hd H _ (hF a))

section collapse
variable (ρ : Op d) (htr : ∑ a, ρ a a = 1)
include htr

lemma aux_ha_P2a : ∑ a, ∑ b, ∑ a', ∑ b', ρ a b * ρ a' b' *
    (if b = a ∧ b' = a' then (1 : ℂ) else 0) = 1 := by
  simp [ite_and, Finset.sum_ite_eq', ← Finset.mul_sum, htr]

omit htr in
lemma aux_ha_P2b : ∑ a, ∑ b, ∑ a', ∑ b', ρ a b * ρ a' b' *
    (if b' = a ∧ b = a' then (1 : ℂ) else 0) = ∑ a, ∑ b, ρ a b * ρ b a := by
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

end collapse

lemma aux_ha_int_sum4 (hd : 0 < d) (H : HaarBasis d)
    (F : Fin d → Fin d → Fin d → Fin d → (Fin d → ℂ) → ℂ)
    (hF : ∀ a b c e, Continuous (F a b c e)) :
    ∫ v, ∑ a, ∑ b, ∑ c, ∑ e, F a b c e v ∂pureHaar H =
      ∑ a, ∑ b, ∑ c, ∑ e, ∫ v, F a b c e v ∂pureHaar H := by
  rw [aux_ha_int_sum hd H _ (fun a => continuous_finsetSum _ fun b _ =>
    continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun e _ => hF a b c e)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aux_ha_int_sum hd H _ (fun b => continuous_finsetSum _ fun c _ =>
    continuous_finsetSum _ fun e _ => hF a b c e)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [aux_ha_int_sum hd H _ (fun c => continuous_finsetSum _ fun e _ => hF a b c e)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [aux_ha_int_sum hd H _ (fun e => hF a b c e)]

lemma aux_ha_E2 (hd : 0 < d) (H : HaarBasis d) (ρ : Op d) (htr : ∑ a, ρ a a = 1) :
    ∫ v, (aux_ha_qf ρ v) ^ 2 ∂pureHaar H =
      (1 + ∑ a, ∑ b, ρ a b * ρ b a) / ((d : ℂ) * (d + 1)) := by
  have hexp : ∀ v : Fin d → ℂ, (aux_ha_qf ρ v) ^ 2 = ∑ a, ∑ b, ∑ a', ∑ b',
      ρ a b * ρ a' b' * (v b * star (v a) * (v b' * star (v a'))) := by
    intro v
    rw [sq]; unfold aux_ha_qf
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    ring
  simp_rw [hexp]
  rw [aux_ha_int_sum4 hd H _ (fun a b a' b' => by fun_prop)]
  have step : ∀ a b a' b', ∫ v, ρ a b * ρ a' b' * (v b * star (v a) * (v b' * star (v a')))
      ∂pureHaar H = ρ a b * ρ a' b' * (if b = a ∧ b' = a' then (1 : ℂ) else 0) /
        ((d : ℂ) * (d + 1)) + ρ a b * ρ a' b' * (if b' = a ∧ b = a' then (1 : ℂ) else 0) /
        ((d : ℂ) * (d + 1)) := by
    intro a b a' b'
    rw [integral_const_mul, aux_ha_mom2 hd H]; ring
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => step a b a' b']
  simp only [Finset.sum_add_distrib, ← Finset.sum_div]
  rw [aux_ha_P2a ρ htr, aux_ha_P2b]
  ring


lemma aux_omi_E1 (hd : 0 < d) (H : HaarBasis d) (ρ : Op d) :
    ∫ v, aux_ha_qf ρ v ∂pureHaar H = (∑ a, ρ a a) / d := by
  unfold aux_ha_qf
  rw [aux_ha_int_sum hd H _ (fun a => by fun_prop)]
  have step : ∀ a, ∫ v, ∑ b, ρ a b * (v b * star (v a)) ∂pureHaar H = ρ a a / d := by
    intro a
    rw [aux_ha_int_sum hd H _ (fun b => by fun_prop)]
    simp_rw [integral_const_mul, aux_ha_mom1 hd H]
    simp only [mul_div_assoc']
    simp [← Finset.sum_div]
  rw [Finset.sum_congr rfl fun a _ => step a, Finset.sum_div]

section frob
open scoped Matrix.Norms.Frobenius
section
open scoped MatrixOrder
lemma aux_pss_factor {d : ℕ} (A : Op d) (hA : A.PosSemidef) : ∃ B : Op d, A = Bᴴ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  exact ⟨B, hB⟩
end


lemma aux_pss_norm_eq (A : Op d) : ‖A‖ = Real.sqrt (∑ p : Fin d × Fin d, ‖A p.1 p.2‖ ^ 2) := by
  rw [frobenius_norm_def, Real.sqrt_eq_rpow,
    Fintype.sum_prod_type' (f := fun i j => ‖A i j‖ ^ 2)]
  simp_rw [Real.rpow_two]

lemma aux_pss_sq (A : Op d) : ‖A‖ ^ 2 = (Aᴴ * A).trace.re := by
  rw [aux_pss_norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fintype.sum_prod_type' (f := fun i j => ‖A i j‖ ^ 2)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

lemma aux_pss_herm_sq (A : Op d) (hA : A.IsHermitian) : ‖A‖ ^ 2 = (A * A).trace.re := by
  rw [aux_pss_sq, hA.eq]

lemma aux_pss_trsq (P : Op d) (hP : P.PosSemidef) : (P * P).trace.re ≤ (P.trace.re) ^ 2 := by
  obtain ⟨B, rfl⟩ := aux_pss_factor P hP
  rw [← aux_pss_herm_sq _ hP.isHermitian, ← aux_pss_sq B]
  have := frobenius_norm_mul Bᴴ B
  rw [frobenius_norm_conjTranspose] at this
  have h0 : ‖Bᴴ * B‖ ^ 2 ≤ (‖B‖ * ‖B‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
  nlinarith [h0]

end frob

lemma aux_omi_haar_bound (hd : 0 < d) (H : HaarBasis d) (K : Op d) (hK : K.PosSemidef)
    (htr : K.trace = d) :
    ∫ v, ((star v.val ⬝ᵥ (K *ᵥ v.val)).re - 1) ^ 2 ∂directionHaar hd H ≤
      ((d : ℝ) - 1) / ((d : ℝ) + 1) := by
  have hcont : Continuous (fun x : Fin d → ℂ => ((star x ⬝ᵥ (K *ᵥ x)).re - 1) ^ 2) := by
    unfold dotProduct Matrix.mulVec dotProduct; fun_prop
  rw [show (∫ v, ((star v.val ⬝ᵥ (K *ᵥ v.val)).re - 1) ^ 2 ∂directionHaar hd H) =
      ∫ x, ((star x ⬝ᵥ (K *ᵥ x)).re - 1) ^ 2 ∂((directionHaar hd H).map Subtype.val) from
      (integral_map measurable_subtype_coe.aemeasurable hcont.aestronglyMeasurable).symm,
    directionHaar_map_val]
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set ρ : Op d := (d : ℂ)⁻¹ • K with hρ
  have hρtr : ∑ a, ρ a a = 1 := by
    have : ∑ a, ρ a a = (d : ℂ)⁻¹ * K.trace := by
      simp [hρ, Matrix.trace, Finset.mul_sum]
    rw [this, htr, inv_mul_cancel₀ hdC]
  have hρpsd : ρ.PosSemidef := hK.smul (by
    rw [inv_nonneg]; exact_mod_cast (Nat.zero_le d))
  have hqf : ∀ x : Fin d → ℂ, star x ⬝ᵥ (K *ᵥ x) = (d : ℂ) * aux_ha_qf ρ x := by
    intro x
    simp only [hρ, aux_ha_qf, dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    field_simp
  have hreal : ∀ x : Fin d → ℂ, (((star x ⬝ᵥ (K *ᵥ x)).re - 1) ^ 2 : ℝ) =
      (((d : ℂ) * aux_ha_qf ρ x - 1) ^ 2 : ℂ).re := by
    intro x
    have h1 : (((star x ⬝ᵥ (K *ᵥ x)).re : ℝ) : ℂ) = star x ⬝ᵥ (K *ᵥ x) := by
      have := Complex.nonneg_iff.mp (hK.dotProduct_mulVec_nonneg x)
      exact Complex.ext rfl (by simp [this.2.symm])
    rw [← hqf, ← h1]
    norm_cast
  simp_rw [hreal]
  have hi : Integrable (fun x : Fin d → ℂ => (((d : ℂ) * aux_ha_qf ρ x - 1) ^ 2 : ℂ)) (pureHaar H) :=
    aux_ha_integrable hd H _ (by unfold aux_ha_qf; fun_prop)
  have hre : ∫ x, (((d : ℂ) * aux_ha_qf ρ x - 1) ^ 2 : ℂ).re ∂pureHaar H =
      (∫ x, (((d : ℂ) * aux_ha_qf ρ x - 1) ^ 2 : ℂ) ∂pureHaar H).re := integral_re hi
  rw [hre]
  have hexp : ∀ x : Fin d → ℂ, (((d : ℂ) * aux_ha_qf ρ x - 1) ^ 2 : ℂ) =
      ((d : ℂ) ^ 2 * (aux_ha_qf ρ x) ^ 2 - (2 * d) * aux_ha_qf ρ x) + 1 := by
    intro x; ring
  simp_rw [hexp]
  have := aux_ha_prob hd H
  have i1 : Integrable (fun x : Fin d → ℂ => (d : ℂ) ^ 2 * (aux_ha_qf ρ x) ^ 2) (pureHaar H) :=
    aux_ha_integrable hd H _ (by unfold aux_ha_qf; fun_prop)
  have i2 : Integrable (fun x : Fin d → ℂ => (2 * (d : ℂ)) * aux_ha_qf ρ x) (pureHaar H) :=
    aux_ha_integrable hd H _ (by unfold aux_ha_qf; fun_prop)
  have i12 : Integrable (fun x : Fin d → ℂ => (d : ℂ) ^ 2 * (aux_ha_qf ρ x) ^ 2 -
      (2 * (d : ℂ)) * aux_ha_qf ρ x) (pureHaar H) := i1.sub i2
  rw [integral_add i12 (integrable_const (1 : ℂ)), integral_sub i1 i2, integral_const_mul,
    integral_const_mul, aux_ha_E2 hd H ρ hρtr, aux_omi_E1 hd H ρ, hρtr]
  simp only [integral_const, probReal_univ, one_smul]
  have hS : (∑ a, ∑ b, ρ a b * ρ b a) = (ρ * ρ).trace := by
    simp [Matrix.trace, Matrix.mul_apply]
  have hS1 : ((ρ * ρ).trace).re ≤ 1 := by
    have := aux_pss_trsq ρ hρpsd
    have htr1 : ρ.trace = 1 := hρtr
    rw [htr1] at this; simpa using this
  rw [hS]
  set S := (ρ * ρ).trace
  have e : (d : ℂ) ^ 2 * ((1 + S) / ((d : ℂ) * (d + 1))) - 2 * d * (1 / d) + 1 =
      ((d : ℂ) * (1 + S) - (d + 1)) / (d + 1) := by
    have : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    field_simp; ring
  rw [e]
  have hd1 : (0 : ℝ) < d + 1 := by linarith
  have : ((((d : ℂ) * (1 + S) - (d + 1)) / (d + 1)) : ℂ).re =
      ((d : ℝ) * (1 + S.re) - (d + 1)) / (d + 1) := by
    rw [show ((d : ℂ) + 1) = (((d : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    simp
  rw [this, div_le_div_iff_of_pos_right hd1]
  nlinarith

lemma aux_omi_klFun_le (x : ℝ) (hx : 0 ≤ x) : InformationTheory.klFun x ≤ (x - 1) ^ 2 := by
  rw [InformationTheory.klFun_apply]
  rcases hx.eq_or_lt with h | h
  · subst h; simp
  · have := Real.log_le_sub_one_of_pos h
    nlinarith [mul_le_mul_of_nonneg_left this hx]

/-- KL between two densities w.r.t. a common measure is bounded by the chi-square integral. -/
lemma aux_omi_kl_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (gt gs : Ω → ℝ) (hgt : Measurable gt) (hgs : Measurable gs) (c : ℝ) (hc : 0 < c)
    (hgt0 : ∀ ω, 0 ≤ gt ω) (hgsc : ∀ ω, c ≤ gs ω)
    [IsFiniteMeasure (μ.withDensity (fun ω => ENNReal.ofReal (gt ω)))]
    [IsFiniteMeasure (μ.withDensity (fun ω => ENNReal.ofReal (gs ω)))] :
    InformationTheory.klDiv (μ.withDensity (fun ω => ENNReal.ofReal (gt ω)))
      (μ.withDensity (fun ω => ENNReal.ofReal (gs ω))) ≤
      ∫⁻ ω, ENNReal.ofReal ((gt ω - gs ω) ^ 2 / gs ω) ∂μ := by
  set P := μ.withDensity (fun ω => ENNReal.ofReal (gt ω))
  set Q := μ.withDensity (fun ω => ENNReal.ofReal (gs ω))
  have hgs0 : ∀ ω, 0 < gs ω := fun ω => hc.trans_le (hgsc ω)
  have hfs : Measurable (fun ω => ENNReal.ofReal (gs ω)) := ENNReal.measurable_ofReal.comp hgs
  have hft : Measurable (fun ω => ENNReal.ofReal (gt ω)) := ENNReal.measurable_ofReal.comp hgt
  have hμQ : μ ≪ Q := withDensity_absolutelyContinuous' hfs.aemeasurable
    (Filter.Eventually.of_forall fun ω => by simp [hgs0 ω])
  have hPQ : P ≪ Q := (withDensity_absolutelyContinuous μ _).trans hμQ
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hPQ]
  have hrn : P.rnDeriv Q =ᵐ[μ] fun ω => (ENNReal.ofReal (gs ω))⁻¹ * ENNReal.ofReal (gt ω) := by
    have h1 := Measure.rnDeriv_withDensity_right P μ hfs.aemeasurable
      (Filter.Eventually.of_forall fun ω => by simp [hgs0 ω])
      (Filter.Eventually.of_forall fun ω => ENNReal.ofReal_ne_top)
    have h2 := Measure.rnDeriv_withDensity μ hft
    filter_upwards [h1, h2] with ω h1 h2
    rw [h1, h2]
  rw [lintegral_withDensity_eq_lintegral_mul₀ hfs.aemeasurable
    (by fun_prop : Measurable fun ω => ENNReal.ofReal
      (InformationTheory.klFun (P.rnDeriv Q ω).toReal)).aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [hrn] with ω hω
  simp only [Pi.mul_apply, hω]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (hgs0 ω).le,
    ENNReal.toReal_ofReal (hgt0 ω), ← ENNReal.ofReal_mul (hgs0 ω).le]
  apply ENNReal.ofReal_le_ofReal
  have hx : 0 ≤ (gs ω)⁻¹ * gt ω := mul_nonneg (inv_nonneg.mpr (hgs0 ω).le) (hgt0 ω)
  have := aux_omi_klFun_le _ hx
  calc gs ω * InformationTheory.klFun ((gs ω)⁻¹ * gt ω) ≤ gs ω * ((gs ω)⁻¹ * gt ω - 1) ^ 2 :=
        mul_le_mul_of_nonneg_left this (hgs0 ω).le
    _ = (gt ω - gs ω) ^ 2 / gs ω := by
      have := (hgs0 ω).ne'
      field_simp



lemma aux_omi_tr_outer (E : Op d) (x : Fin d → ℂ) :
    (outer x * E).trace = star x ⬝ᵥ (E *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outer, dotProduct, Matrix.mulVec,
    Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma aux_omi_quad_real (E : Op d) (hE : E.PosSemidef) (x : Fin d → ℂ) :
    (((star x ⬝ᵥ (E *ᵥ x)).re : ℝ) : ℂ) = star x ⬝ᵥ (E *ᵥ x) ∧ 0 ≤ (star x ⬝ᵥ (E *ᵥ x)).re := by
  have h := Complex.nonneg_iff.mp (hE.dotProduct_mulVec_nonneg x)
  refine ⟨?_, h.1⟩
  apply Complex.ext <;> simp [h.2]

lemma aux_omi_polar_quad (E : Op d) (a b : Fin d) (c : ℂ) :
    star (Pi.single a 1 + c • Pi.single b 1 : Fin d → ℂ) ⬝ᵥ
      (E *ᵥ (Pi.single a 1 + c • Pi.single b 1)) =
      E a a + c * E a b + star c * E b a + star c * c * E b b := by
  simp only [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
    add_dotProduct, dotProduct_smul, smul_dotProduct, Pi.star_single, star_one,
    Matrix.mulVec_single_one, single_one_dotProduct, smul_eq_mul]
  simp [Matrix.col_apply]
  ring

lemma aux_omi_polar (E : Op d) (a b : Fin d) :
    (1 / 4 : ℂ) * ∑ k : Fin 4, star (Complex.I ^ (k : ℕ)) *
      (star (Pi.single a 1 + (Complex.I ^ (k : ℕ)) • Pi.single b 1 : Fin d → ℂ) ⬝ᵥ
        (E *ᵥ (Pi.single a 1 + (Complex.I ^ (k : ℕ)) • Pi.single b 1))) = E a b := by
  simp only [aux_omi_polar_quad, Fin.sum_univ_four]
  simp [pow_succ, Complex.ext_iff]
  constructor <;> ring

section povm
variable (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω] (M : POVM d Ω)

def aux_omi_θ0 : Set.Icc (0 : ℝ) 1 := ⟨0, by simp⟩

/-- Reference measure: the Born law of the maximally mixed state. -/
def aux_omi_μ : Measure Ω := spikeOutcome hd M aux_omi_θ0 (haarDirection hd 1)

instance aux_omi_μ_prob : IsProbabilityMeasure (aux_omi_μ hd M) := by
  unfold aux_omi_μ; infer_instance

lemma aux_omi_spike_apply (θ : Set.Icc (0 : ℝ) 1) (v : Direction d) (A : Set Ω)
    (hA : MeasurableSet A) :
    spikeOutcome hd M θ v A = ENNReal.ofReal ((1 - θ.val) / d * (M.effect A).trace.re +
      θ.val * (outer v.val * M.effect A).trace.re) := by
  unfold spikeOutcome
  rw [M.born_eq _ _ hA]
  congr 1
  simp only [spikeState, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
    Matrix.trace_smul, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

lemma aux_omi_tr_nonneg (A : Set Ω) (hA : MeasurableSet A) : 0 ≤ (M.effect A).trace.re :=
  (Complex.nonneg_iff.mp (M.positive A hA).trace_nonneg).1

lemma aux_omi_μ_real (A : Set Ω) (hA : MeasurableSet A) :
    (aux_omi_μ hd M).real A = (M.effect A).trace.re / d := by
  rw [measureReal_def, aux_omi_μ, aux_omi_spike_apply hd M _ _ A hA]
  simp only [aux_omi_θ0, sub_zero, zero_mul, add_zero]
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (aux_omi_tr_nonneg M A hA))]
  ring

lemma aux_omi_born_ac (ρ : State d) : M.born ρ ≪ aux_omi_μ hd M := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [aux_omi_μ, aux_omi_spike_apply hd M _ _ A hA] at h0
  simp only [aux_omi_θ0, sub_zero, zero_mul, add_zero, ENNReal.ofReal_eq_zero] at h0
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have htr0 : (M.effect A).trace.re = 0 := by
    have := aux_omi_tr_nonneg M A hA
    have h1 : (M.effect A).trace.re ≤ 0 := by
      have : 1 / (d : ℝ) * (M.effect A).trace.re ≤ 0 := h0
      rw [one_div, inv_mul_le_iff₀ hd'] at this; simpa using this
    linarith
  have htr : (M.effect A).trace = 0 := by
    have h := Complex.nonneg_iff.mp (M.positive A hA).trace_nonneg
    apply Complex.ext
    · simpa using htr0
    · simpa using h.2.symm
  have hE : M.effect A = 0 := ((M.positive A hA).trace_eq_zero_iff).mp htr
  rw [M.born_eq _ _ hA, hE]
  simp

def aux_omi_N (y : Fin d → ℂ) : ℝ := ∑ i, ‖y i‖ ^ 2

lemma aux_omi_tr_outer_N (y : Fin d → ℂ) : (outer y).trace = (aux_omi_N y : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, outer, aux_omi_N]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.mul_conj']

lemma aux_omi_N_pos (y : Fin d → ℂ) (hy : y ≠ 0) : 0 < aux_omi_N y := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h; push Not at h; exact hy (funext h)
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))

def aux_omi_σ (y : Fin d → ℂ) : State d := by
  classical
  exact if h : y = 0 then spikeState hd aux_omi_θ0 (haarDirection hd 1) else
    ⟨(aux_omi_N y)⁻¹ • outer y,
      (Matrix.posSemidef_vecMulVec_self_star y).smul (inv_nonneg.mpr (aux_omi_N_pos y h).le),
      by rw [Matrix.trace_smul, aux_omi_tr_outer_N, Complex.real_smul]
         push_cast
         exact inv_mul_cancel₀ (by exact_mod_cast (aux_omi_N_pos y h).ne')⟩

lemma aux_omi_σ_eval (y : Fin d → ℂ) (A : Set Ω) (hA : MeasurableSet A) :
    aux_omi_N y * ((M.born (aux_omi_σ hd y)).real A) =
      (star y ⬝ᵥ (M.effect A *ᵥ y)).re := by
  classical
  by_cases hy : y = 0
  · subst hy; simp [aux_omi_N]
  · have hN := aux_omi_N_pos y hy
    rw [measureReal_def, M.born_eq _ _ hA]
    simp only [aux_omi_σ, hy, dite_false]
    rw [Matrix.smul_mul, Matrix.trace_smul, aux_omi_tr_outer, Complex.real_smul, Complex.re_ofReal_mul]
    rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hN.le)
      (aux_omi_quad_real _ (M.positive A hA) y).2)]
    field_simp

def aux_omi_h (y : Fin d → ℂ) (ω : Ω) : ℝ :=
  aux_omi_N y * ((M.born (aux_omi_σ hd y)).rnDeriv (aux_omi_μ hd M) ω).toReal

lemma aux_omi_h_meas (y : Fin d → ℂ) : Measurable (aux_omi_h hd M y) :=
  measurable_const.mul (Measure.measurable_rnDeriv _ _).ennreal_toReal

lemma aux_omi_h_integrable (y : Fin d → ℂ) : Integrable (aux_omi_h hd M y) (aux_omi_μ hd M) := by
  have := M.markov
  exact (Measure.integrable_toReal_rnDeriv).const_mul _

lemma aux_omi_h_int (y : Fin d → ℂ) (A : Set Ω) (hA : MeasurableSet A) :
    ∫ ω in A, aux_omi_h hd M y ω ∂aux_omi_μ hd M = (star y ⬝ᵥ (M.effect A *ᵥ y)).re := by
  have := M.markov
  unfold aux_omi_h
  rw [integral_const_mul, Measure.setIntegral_toReal_rnDeriv (aux_omi_born_ac hd M _) A,
    aux_omi_σ_eval hd M y A hA]

def aux_omi_y (a b : Fin d) (k : Fin 4) : Fin d → ℂ :=
  Pi.single a 1 + (Complex.I ^ (k : ℕ)) • Pi.single b 1

def aux_omi_G (a b : Fin d) (ω : Ω) : ℂ :=
  (1 / 4 : ℂ) * ∑ k : Fin 4, star (Complex.I ^ (k : ℕ)) * (aux_omi_h hd M (aux_omi_y a b k) ω : ℂ)

lemma aux_omi_G_meas (a b : Fin d) : Measurable (aux_omi_G hd M a b) := by
  unfold aux_omi_G
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ => measurable_const.mul ?_)
  exact Complex.measurable_ofReal.comp (aux_omi_h_meas hd M _)

lemma aux_omi_G_integrable (a b : Fin d) : Integrable (aux_omi_G hd M a b) (aux_omi_μ hd M) := by
  unfold aux_omi_G
  exact (integrable_finsetSum _ fun k _ =>
    ((aux_omi_h_integrable hd M (aux_omi_y a b k)).ofReal).const_mul _).const_mul _

lemma aux_omi_G_int (a b : Fin d) (A : Set Ω) (hA : MeasurableSet A) :
    ∫ ω in A, aux_omi_G hd M a b ω ∂aux_omi_μ hd M = M.effect A a b := by
  have hk : ∀ k : Fin 4, Integrable (fun ω => star (Complex.I ^ (k : ℕ)) *
      (aux_omi_h hd M (aux_omi_y a b k) ω : ℂ)) ((aux_omi_μ hd M).restrict A) :=
    fun k => Integrable.integrableOn (((aux_omi_h_integrable hd M (aux_omi_y a b k)).ofReal).const_mul
      (star (Complex.I ^ (k : ℕ))))
  have h1 : ∫ ω in A, (∑ k : Fin 4, star (Complex.I ^ (k : ℕ)) *
      (aux_omi_h hd M (aux_omi_y a b k) ω : ℂ)) ∂aux_omi_μ hd M =
      ∑ k : Fin 4, ∫ ω in A, star (Complex.I ^ (k : ℕ)) *
      (aux_omi_h hd M (aux_omi_y a b k) ω : ℂ) ∂aux_omi_μ hd M :=
    integral_finsetSum _ (fun k _ => hk k)
  have h2 : ∀ k : Fin 4, ∫ ω in A, star (Complex.I ^ (k : ℕ)) *
      (aux_omi_h hd M (aux_omi_y a b k) ω : ℂ) ∂aux_omi_μ hd M =
      star (Complex.I ^ (k : ℕ)) * (star (aux_omi_y a b k) ⬝ᵥ (M.effect A *ᵥ aux_omi_y a b k)) := by
    intro k
    rw [integral_const_mul, integral_complex_ofReal, aux_omi_h_int hd M _ A hA,
      (aux_omi_quad_real _ (M.positive A hA) _).1]
  unfold aux_omi_G
  rw [integral_const_mul, h1, Finset.sum_congr rfl fun k _ => h2 k]
  exact aux_omi_polar (M.effect A) a b

def aux_omi_Q (x : Fin d → ℂ) (ω : Ω) : ℂ :=
  ∑ a, ∑ b, star (x a) * x b * aux_omi_G hd M a b ω

lemma aux_omi_Q_integrable (x : Fin d → ℂ) : Integrable (aux_omi_Q hd M x) (aux_omi_μ hd M) := by
  unfold aux_omi_Q
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (aux_omi_G_integrable hd M a b).const_mul _

lemma aux_omi_Q_int (x : Fin d → ℂ) (A : Set Ω) (hA : MeasurableSet A) :
    ∫ ω in A, aux_omi_Q hd M x ω ∂aux_omi_μ hd M = star x ⬝ᵥ (M.effect A *ᵥ x) := by
  unfold aux_omi_Q
  rw [integral_finsetSum _ (fun a _ => (integrable_finsetSum _ fun b _ =>
    (aux_omi_G_integrable hd M a b).const_mul _).integrableOn)]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => ((aux_omi_G_integrable hd M a b).const_mul _).integrableOn)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, aux_omi_G_int hd M a b A hA]
  ring

lemma aux_omi_φ_int (x : Fin d → ℂ) (A : Set Ω) (hA : MeasurableSet A) :
    ∫ ω in A, (aux_omi_Q hd M x ω).re ∂aux_omi_μ hd M = (star x ⬝ᵥ (M.effect A *ᵥ x)).re := by
  rw [← aux_omi_Q_int hd M x A hA]
  exact integral_re (aux_omi_Q_integrable hd M x).integrableOn

lemma aux_omi_φ_nonneg (x : Fin d → ℂ) : ∀ᵐ ω ∂aux_omi_μ hd M, 0 ≤ (aux_omi_Q hd M x ω).re := by
  have hi : Integrable (fun ω => (aux_omi_Q hd M x ω).re) (aux_omi_μ hd M) :=
    (aux_omi_Q_integrable hd M x).re
  have := ae_nonneg_of_forall_setIntegral_nonneg hi
    (fun A hA _ => by rw [aux_omi_φ_int hd M x A hA]; exact (aux_omi_quad_real _ (M.positive A hA) x).2)
  filter_upwards [this] with ω h using h

lemma aux_omi_tr_ae : ∀ᵐ ω ∂aux_omi_μ hd M, ∑ a, (aux_omi_G hd M a a ω).re = d := by
  have hint : Integrable (fun ω => ∑ a, (aux_omi_G hd M a a ω).re) (aux_omi_μ hd M) :=
    integrable_finsetSum _ fun a _ => (aux_omi_G_integrable hd M a a).re
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun A _ _ => hint.integrableOn)
    (fun A _ _ => (integrable_const _).integrableOn) (fun A hA _ => ?_)
  have hre : ∀ a, Integrable (fun ω => (aux_omi_G hd M a a ω).re) (aux_omi_μ hd M) :=
    fun a => (aux_omi_G_integrable hd M a a).re
  rw [integral_finsetSum _ (fun a _ => (hre a).integrableOn)]
  have hre2 : ∀ a, ∫ ω in A, (aux_omi_G hd M a a ω).re ∂aux_omi_μ hd M = (M.effect A a a).re := by
    intro a
    rw [← aux_omi_G_int hd M a a A hA]
    exact integral_re (aux_omi_G_integrable hd M a a).integrableOn
  simp_rw [hre2]
  rw [setIntegral_const, smul_eq_mul, aux_omi_μ_real hd M A hA]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [div_mul_cancel₀ _ hd']
  simp [Matrix.trace, Complex.re_sum]


def aux_omi_K (ω : Ω) : Op d :=
  Matrix.of fun a b => (aux_omi_G hd M a b ω + star (aux_omi_G hd M b a ω)) / 2

lemma aux_omi_K_quad (x : Fin d → ℂ) (ω : Ω) :
    star x ⬝ᵥ (aux_omi_K hd M ω *ᵥ x) = ((aux_omi_Q hd M x ω).re : ℂ) := by
  have hs : star (aux_omi_Q hd M x ω) =
      ∑ a, ∑ b, star (x a) * x b * star (aux_omi_G hd M b a ω) := by
    unfold aux_omi_Q
    simp only [star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [Complex.re_eq_add_conj, ← Complex.star_def, hs]
  unfold aux_omi_Q aux_omi_K
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma aux_omi_Q_cont (ω : Ω) : Continuous fun x : Fin d → ℂ => (aux_omi_Q hd M x ω).re := by
  unfold aux_omi_Q; fun_prop

lemma aux_omi_dense : DenseRange (fun (q : Fin d → ℚ × ℚ) (i : Fin d) =>
    (((q i).1 : ℝ) : ℂ) + (((q i).2 : ℝ) : ℂ) * Complex.I) := by
  have h1 : DenseRange (fun p : ℚ × ℚ => (((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I)) := by
    have hq : DenseRange (Prod.map (fun r : ℚ => (r : ℝ)) (fun r : ℚ => (r : ℝ))) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have hs : DenseRange (fun p : ℝ × ℝ => ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) := by
      refine Function.Surjective.denseRange fun z => ⟨(z.re, z.im), ?_⟩
      simp
    exact hs.comp hq (by fun_prop)
  exact DenseRange.piMap (fun _ => h1)

lemma aux_omi_K_ae : ∀ᵐ ω ∂aux_omi_μ hd M,
    (aux_omi_K hd M ω).PosSemidef ∧ (aux_omi_K hd M ω).trace = d := by
  set e := (fun (q : Fin d → ℚ × ℚ) (i : Fin d) =>
    (((q i).1 : ℝ) : ℂ) + (((q i).2 : ℝ) : ℂ) * Complex.I) with he
  have h1 : ∀ᵐ ω ∂aux_omi_μ hd M, ∀ q, 0 ≤ (aux_omi_Q hd M (e q) ω).re :=
    ae_all_iff.mpr fun q => aux_omi_φ_nonneg hd M (e q)
  filter_upwards [h1, aux_omi_tr_ae hd M] with ω hω htr
  have hall : ∀ x, 0 ≤ (aux_omi_Q hd M x ω).re := fun x =>
    (aux_omi_dense (d := d)).induction_on (p := fun x => 0 ≤ (aux_omi_Q hd M x ω).re) x
      (isClosed_le continuous_const (aux_omi_Q_cont hd M ω)) hω
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_, ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, aux_omi_K, Matrix.of_apply, star_div₀, star_add,
      star_star]
    simp [add_comm]
  · rw [aux_omi_K_quad]; exact_mod_cast hall x
  · simp only [Matrix.trace, Matrix.diag, aux_omi_K, Matrix.of_apply]
    rw [show ((d : ℕ) : ℂ) = ((d : ℝ) : ℂ) by simp, ← htr]; push_cast
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_eq_add_conj, Complex.star_def]

def aux_omi_m (x : Fin d → ℂ) (ω : Ω) : ℝ := max (aux_omi_Q hd M x ω).re 0

def aux_omi_g (θ : ℝ) (x : Fin d → ℂ) (ω : Ω) : ℝ := 1 - θ + θ * aux_omi_m hd M x ω

lemma aux_omi_Q_meas (x : Fin d → ℂ) : Measurable (aux_omi_Q hd M x) := by
  unfold aux_omi_Q
  exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
    measurable_const.mul (aux_omi_G_meas hd M a b)

lemma aux_omi_m_meas (x : Fin d → ℂ) : Measurable (aux_omi_m hd M x) :=
  (Complex.measurable_re.comp (aux_omi_Q_meas hd M x)).max measurable_const

lemma aux_omi_g_meas (θ : ℝ) (x : Fin d → ℂ) : Measurable (aux_omi_g hd M θ x) :=
  measurable_const.add (measurable_const.mul (aux_omi_m_meas hd M x))

lemma aux_omi_g_ge (θ : Set.Icc (0 : ℝ) 1) (x : Fin d → ℂ) (ω : Ω) :
    1 - θ.val ≤ aux_omi_g hd M θ.val x ω := by
  unfold aux_omi_g aux_omi_m
  have := mul_nonneg θ.2.1 (le_max_right (aux_omi_Q hd M x ω).re 0)
  linarith

lemma aux_omi_m_int (x : Fin d → ℂ) (A : Set Ω) (hA : MeasurableSet A) :
    ∫ ω in A, aux_omi_m hd M x ω ∂aux_omi_μ hd M = (star x ⬝ᵥ (M.effect A *ᵥ x)).re := by
  rw [← aux_omi_φ_int hd M x A hA]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (aux_omi_φ_nonneg hd M x)] with ω h
  exact max_eq_left h

lemma aux_omi_m_integrable (x : Fin d → ℂ) : Integrable (aux_omi_m hd M x) (aux_omi_μ hd M) :=
  (aux_omi_Q_integrable hd M x).re.sup (integrable_const 0)

lemma aux_omi_spike_eq (θ : Set.Icc (0 : ℝ) 1) (v : Direction d) :
    spikeOutcome hd M θ v =
      (aux_omi_μ hd M).withDensity (fun ω => ENNReal.ofReal (aux_omi_g hd M θ.val v.val ω)) := by
  ext A hA
  rw [withDensity_apply _ hA, aux_omi_spike_apply hd M θ v A hA]
  have hgi : Integrable (aux_omi_g hd M θ.val v.val) (aux_omi_μ hd M) :=
    (integrable_const _).add ((aux_omi_m_integrable hd M v.val).const_mul _)
  have hg0 : ∀ ω, 0 ≤ aux_omi_g hd M θ.val v.val ω := fun ω =>
    (sub_nonneg.mpr θ.2.2).trans (aux_omi_g_ge hd M θ v.val ω)
  rw [← ofReal_integral_eq_lintegral_ofReal hgi.integrableOn (ae_of_all _ hg0)]
  congr 1
  unfold aux_omi_g
  rw [integral_add (integrable_const _).integrableOn
    ((aux_omi_m_integrable hd M v.val).const_mul _).integrableOn, integral_const_mul,
    aux_omi_m_int hd M v.val A hA, setIntegral_const, smul_eq_mul, aux_omi_μ_real hd M A hA,
    aux_omi_tr_outer]
  ring

end povm

section final
variable (hd : 0 < d) {Ω : Type*} [MeasurableSpace Ω] (M : POVM d Ω)

lemma aux_omi_kl_v (s t : Set.Icc (0 : ℝ) 1) (hs : s.val < 1) (v : Direction d) :
    InformationTheory.klDiv (spikeOutcome hd M t v) (spikeOutcome hd M s v) ≤
      ∫⁻ ω, ENNReal.ofReal ((t.val - s.val) ^ 2 / (1 - s.val) *
        (aux_omi_m hd M v.val ω - 1) ^ 2) ∂aux_omi_μ hd M := by
  have ht' := aux_omi_spike_eq hd M t v
  have hs' := aux_omi_spike_eq hd M s v
  have : IsFiniteMeasure ((aux_omi_μ hd M).withDensity
      (fun ω => ENNReal.ofReal (aux_omi_g hd M t.val v.val ω))) := by
    rw [← ht']; infer_instance
  have : IsFiniteMeasure ((aux_omi_μ hd M).withDensity
      (fun ω => ENNReal.ofReal (aux_omi_g hd M s.val v.val ω))) := by
    rw [← hs']; infer_instance
  have hs1 : 0 < 1 - s.val := by linarith
  rw [ht', hs']
  refine (aux_omi_kl_le _ _ _ (aux_omi_g_meas hd M _ _) (aux_omi_g_meas hd M _ _) (1 - s.val) hs1
    (fun ω => (sub_nonneg.mpr t.2.2).trans (aux_omi_g_ge hd M t v.val ω))
    (aux_omi_g_ge hd M s v.val)).trans ?_
  refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
  have hge := aux_omi_g_ge hd M s v.val ω
  have hdiff : aux_omi_g hd M t.val v.val ω - aux_omi_g hd M s.val v.val ω =
      (t.val - s.val) * (aux_omi_m hd M v.val ω - 1) := by
    unfold aux_omi_g; ring
  rw [hdiff, mul_pow, div_mul_eq_mul_div, mul_comm ((t.val - s.val) ^ 2)]
  exact div_le_div_of_nonneg_left (by positivity) hs1 hge

lemma aux_omi_F_meas (c : ℝ) : Measurable (Function.uncurry fun (v : Direction d) (ω : Ω) =>
    ENNReal.ofReal (c * (aux_omi_m hd M v.val ω - 1) ^ 2)) := by
  have hQ : Measurable fun p : Direction d × Ω => aux_omi_Q hd M p.1.val p.2 := by
    unfold aux_omi_Q
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    have h1 : Measurable fun p : Direction d × Ω => star (p.1.val a) * p.1.val b :=
      (Continuous.measurable (f := fun v : Direction d => star (v.val a) * v.val b)
        (((continuous_apply a).comp continuous_subtype_val).star.mul
          ((continuous_apply b).comp continuous_subtype_val))).comp measurable_fst
    exact h1.mul ((aux_omi_G_meas hd M a b).comp measurable_snd)
  have hm : Measurable fun p : Direction d × Ω => aux_omi_m hd M p.1.val p.2 :=
    (Complex.measurable_re.comp hQ).max measurable_const
  exact ENNReal.measurable_ofReal.comp (measurable_const.mul ((hm.sub_const 1).pow_const 2))

lemma aux_omi_inner (H : HaarBasis d) (c : ℝ) (hc : 0 ≤ c) (ω : Ω)
    (hK : (aux_omi_K hd M ω).PosSemidef) (htr : (aux_omi_K hd M ω).trace = d) :
    ∫⁻ v, ENNReal.ofReal (c * (aux_omi_m hd M v.val ω - 1) ^ 2) ∂directionHaar hd H ≤
      ENNReal.ofReal (c * (((d : ℝ) - 1) / ((d : ℝ) + 1))) := by
  set K := aux_omi_K hd M ω
  have hm : ∀ v : Direction d, aux_omi_m hd M v.val ω = (star v.val ⬝ᵥ (K *ᵥ v.val)).re := by
    intro v
    have h := aux_omi_K_quad hd M v.val ω
    have h0 : 0 ≤ (aux_omi_Q hd M v.val ω).re := by
      have := hK.dotProduct_mulVec_nonneg v.val
      rw [h] at this; exact_mod_cast this
    rw [aux_omi_m, max_eq_left h0, h, Complex.ofReal_re]
  simp_rw [hm]
  have hcont : Continuous (fun x : Fin d → ℂ => c * ((star x ⬝ᵥ (K *ᵥ x)).re - 1) ^ 2) := by
    unfold dotProduct Matrix.mulVec dotProduct; fun_prop
  have hint : Integrable (fun v : Direction d => c * ((star v.val ⬝ᵥ (K *ᵥ v.val)).re - 1) ^ 2)
      (directionHaar hd H) := by
    have h1 : Integrable (fun x : Fin d → ℂ => c * ((star x ⬝ᵥ (K *ᵥ x)).re - 1) ^ 2)
        ((directionHaar hd H).map Subtype.val) := by
      rw [directionHaar_map_val]; exact aux_ha_integrable hd H _ hcont
    exact (integrable_map_measure hcont.aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).mp h1
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun v => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (aux_omi_haar_bound hd H K hK htr) hc

end final

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    {Ω : Type*} [MeasurableSpace Ω] (M : POVM d Ω)
    (s t : Set.Icc (0 : ℝ) 1) (hs : s.val < 1) (ht : t.val < 1) :
    haarInformation hd H M s t ≤
      ENNReal.ofReal ((t.val-s.val)^2 / (1-s.val) * (((d : ℝ)-1)/((d : ℝ)+1))) ∧
    ENNReal.ofReal ((t.val-s.val)^2 / (1-s.val) * (((d : ℝ)-1)/((d : ℝ)+1))) ≤
      ENNReal.ofReal ((t.val-s.val)^2 / (1-s.val)) := by
  have hc : 0 ≤ (t.val-s.val)^2 / (1-s.val) := div_nonneg (sq_nonneg _) (by linarith)
  have hdd : ((d : ℝ)-1)/((d : ℝ)+1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  refine ⟨?_, ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hc hdd)⟩
  unfold haarInformation
  calc ∫⁻ v, InformationTheory.klDiv (spikeOutcome hd M t v) (spikeOutcome hd M s v)
        ∂directionHaar hd H
      ≤ ∫⁻ v, ∫⁻ ω, ENNReal.ofReal ((t.val - s.val) ^ 2 / (1 - s.val) *
          (aux_omi_m hd M v.val ω - 1) ^ 2) ∂aux_omi_μ hd M ∂directionHaar hd H :=
        lintegral_mono fun v => aux_omi_kl_v hd M s t hs v
    _ = ∫⁻ ω, ∫⁻ v, ENNReal.ofReal ((t.val - s.val) ^ 2 / (1 - s.val) *
          (aux_omi_m hd M v.val ω - 1) ^ 2) ∂directionHaar hd H ∂aux_omi_μ hd M :=
        lintegral_lintegral_swap (aux_omi_F_meas hd M _).aemeasurable
    _ ≤ ∫⁻ _ω, ENNReal.ofReal ((t.val-s.val)^2 / (1-s.val) * (((d : ℝ)-1)/((d : ℝ)+1)))
          ∂aux_omi_μ hd M := by
        refine lintegral_mono_ae ?_
        filter_upwards [aux_omi_K_ae hd M] with ω hω
        exact aux_omi_inner hd M H _ hc ω hω.1 hω.2
    _ = _ := by simp
