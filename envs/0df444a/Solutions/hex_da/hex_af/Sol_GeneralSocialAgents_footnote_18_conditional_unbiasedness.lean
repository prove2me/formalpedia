-- Prove2me | solution 1 for GeneralSocialAgents.footnote_18_conditional_unbiasedness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:49:52.452586+00:00
-- url     : https://prove2.me/submissions/96e40239-830d-428b-913d-edbcef840d6d

import Definitions.hex_a4.hex_31.Def_GeneralSocialAgents_IsSamplingModel

set_option linter.unusedSectionVars false

namespace GeneralSocialAgents.Prop1Aux
open MeasureTheory ProbabilityTheory GeneralSocialAgents
open scoped ENNReal NNReal

variable {X Y : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Countable Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]

/-- Square integrability of the log ratio at every setting, from Assumption 3 and full support. -/
lemma memLp_logRatio (π : PMF X) (P Q₁ Q₂ : X → PMF Y) (hπ : FullSupport π)
    (hA3 : Assumption3 π P Q₁ Q₂) (x : X) : MemLp (logRatio Q₁ Q₂ x) 2 (P x).toMeasure := by
  have hmeas : AEStronglyMeasurable (logRatio Q₁ Q₂ x) (P x).toMeasure :=
    Measurable.of_discrete.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => sq_nonneg _), lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hx : π x * ∑' y, P x y * ENNReal.ofReal (logRatio Q₁ Q₂ x y ^ 2) < ⊤ :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun x => π x * ∑' y, P x y *
      ENNReal.ofReal (logRatio Q₁ Q₂ x y ^ 2)) (fun _ _ => bot_le) (Finset.mem_univ x)) hA3.2
  have hne : π x ≠ 0 := (hπ x).ne'
  have : ∑' y, P x y * ENNReal.ofReal (logRatio Q₁ Q₂ x y ^ 2) < ⊤ := by
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc, ENNReal.mul_top hne] at hx
    exact lt_irrefl _ hx
  simpa [mul_comm] using this

/-- The i.i.d. response-sequence law at setting `x`. -/
noncomputable abbrev ν (P : X → PMF Y) (x : X) : Measure (ℕ → Y) :=
  Measure.infinitePi fun _ : ℕ => (P x).toMeasure

variable (π : PMF X) (P Q₁ Q₂ : X → PMF Y) (m : X → ℕ)

lemma measurable_coord (x : X) (j : ℕ) :
    Measurable fun ys : ℕ → Y => logRatio Q₁ Q₂ x (ys j) :=
  (Measurable.of_discrete (f := logRatio Q₁ Q₂ x)).comp (measurable_pi_apply j)

lemma integral_coord (x : X) (j : ℕ) :
    ∫ ys, logRatio Q₁ Q₂ x (ys j) ∂(ν P x) = Lambda P Q₁ Q₂ x := by
  have h := integral_map (μ := ν P x) (measurable_pi_apply j).aemeasurable
      (f := logRatio Q₁ Q₂ x) Measurable.of_discrete.aestronglyMeasurable
  rw [Measure.infinitePi_map_eval] at h
  exact h.symm

lemma variance_coord (x : X) (j : ℕ) :
    Var[fun ys : ℕ → Y => logRatio Q₁ Q₂ x (ys j); ν P x] = Vx P Q₁ Q₂ x := by
  have h := variance_map (μ := ν P x) (X := logRatio Q₁ Q₂ x) (Y := fun ys : ℕ → Y => ys j)
    Measurable.of_discrete.aemeasurable (measurable_pi_apply j).aemeasurable
  rw [Measure.infinitePi_map_eval] at h
  exact h.symm

variable {π P Q₁ Q₂} in
lemma memLp_coord (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂) (x : X) (j : ℕ) :
    MemLp (fun ys : ℕ → Y => logRatio Q₁ Q₂ x (ys j)) 2 (ν P x) :=
  (memLp_logRatio π P Q₁ Q₂ hπ hA3 x).comp_measurePreserving
    (measurePreserving_eval_infinitePi (fun _ : ℕ => (P x).toMeasure) j)

lemma measurable_est (x : X) : Measurable (perSettingEstimate Q₁ Q₂ m x) := by
  show Measurable fun ys : ℕ → Y => (m x : ℝ)⁻¹ * ∑ j ∈ Finset.range (m x), logRatio Q₁ Q₂ x (ys j)
  exact (Finset.measurable_sum _ fun j _ => measurable_coord Q₁ Q₂ x j).const_mul _

variable {π P Q₁ Q₂} in
lemma memLp_est (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂) (x : X) :
    MemLp (perSettingEstimate Q₁ Q₂ m x) 2 (ν P x) := by
  show MemLp (fun ys : ℕ → Y => (m x : ℝ)⁻¹ * ∑ j ∈ Finset.range (m x), logRatio Q₁ Q₂ x (ys j))
    2 (ν P x)
  exact (memLp_finsetSum _ fun j _ => memLp_coord hπ hA3 x j).const_mul _

variable {π P Q₁ Q₂ m} in
lemma integral_est (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂)
    (x : X) : ∫ ys, perSettingEstimate Q₁ Q₂ m x ys ∂(ν P x) = Lambda P Q₁ Q₂ x := by
  unfold perSettingEstimate
  rw [integral_const_mul, integral_finsetSum _ fun j _ =>
    (memLp_coord hπ hA3 x j).integrable (by norm_num)]
  simp_rw [integral_coord]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by have := hm x; positivity), one_mul]

variable {π P Q₁ Q₂ m} in
lemma variance_est (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂)
    (x : X) : Var[perSettingEstimate Q₁ Q₂ m x; ν P x] = (m x : ℝ)⁻¹ * Vx P Q₁ Q₂ x := by
  have hsum : (fun ys : ℕ → Y => ∑ j ∈ Finset.range (m x), logRatio Q₁ Q₂ x (ys j)) =
      ∑ j ∈ Finset.range (m x), fun ys : ℕ → Y => logRatio Q₁ Q₂ x (ys j) := by
    ext ys; simp [Finset.sum_apply]
  have hind : iIndepFun (fun j (ys : ℕ → Y) => logRatio Q₁ Q₂ x (ys j)) (ν P x) :=
    iIndepFun_infinitePi (X := fun _ : ℕ => logRatio Q₁ Q₂ x) fun _ => Measurable.of_discrete
  have hm0 : (m x : ℝ) ≠ 0 := by have := hm x; positivity
  show Var[fun ys : ℕ → Y => (m x : ℝ)⁻¹ * (fun ys : ℕ → Y =>
    ∑ j ∈ Finset.range (m x), logRatio Q₁ Q₂ x (ys j)) ys; ν P x] = _
  rw [variance_const_mul, hsum, IndepFun.variance_sum (fun j _ => memLp_coord hπ hA3 x j)
    (fun i _ j _ hij => hind.indepFun hij)]
  simp_rw [variance_coord]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

variable {π P Q₁ Q₂ m} in
lemma integral_est_sq (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂)
    (x : X) : ∫ ys, perSettingEstimate Q₁ Q₂ m x ys ^ 2 ∂(ν P x) =
      (m x : ℝ)⁻¹ * Vx P Q₁ Q₂ x + Lambda P Q₁ Q₂ x ^ 2 := by
  have h := variance_eq_sub (memLp_est m hπ hA3 x)
  rw [variance_est hm hπ hA3, integral_est hm hπ hA3] at h
  simp only [Pi.pow_apply] at h
  linarith

/-! ### The cell law -/

lemma cellLaw_eq : cellLaw π P = ∑ x, π x • Measure.map (Prod.mk x) (ν P x) := by
  simp only [cellLaw, Measure.dirac_prod]

variable {π P} in
lemma integrable_cell {φ : X × (ℕ → Y) → ℝ}
    (h : ∀ x, Integrable (fun ys => φ (x, ys)) (ν P x)) : Integrable φ (cellLaw π P) := by
  rw [cellLaw_eq, integrable_finsetSum_measure]
  intro x _
  exact ((measurableEmbedding_prodMk_left x).integrable_map_iff.2 (h x)).smul_measure
    (PMF.apply_ne_top π x)

variable {π P} in
lemma integral_cell {φ : X × (ℕ → Y) → ℝ}
    (h : ∀ x, Integrable (fun ys => φ (x, ys)) (ν P x)) :
    ∫ p, φ p ∂(cellLaw π P) = ∑ x, (π x).toReal * ∫ ys, φ (x, ys) ∂(ν P x) := by
  rw [cellLaw_eq, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_smul_measure, (measurableEmbedding_prodMk_left x).integral_map, smul_eq_mul]
  · intro x _
    exact ((measurableEmbedding_prodMk_left x).integrable_map_iff.2 (h x)).smul_measure
      (PMF.apply_ne_top π x)

instance : IsProbabilityMeasure (cellLaw π P) := by
  constructor
  rw [cellLaw_eq]
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  simp [Measure.map_apply measurable_prodMk_left MeasurableSet.univ]
  have := π.tsum_coe
  rwa [tsum_fintype] at this


/-- The per-setting estimate as a function of a cell. -/
noncomputable def g (p : X × (ℕ → Y)) : ℝ := perSettingEstimate Q₁ Q₂ m p.1 p.2

lemma measurable_g : Measurable (g (X := X) (Y := Y) Q₁ Q₂ m) :=
  measurable_from_prod_countable_right fun x => measurable_est Q₁ Q₂ m x

variable {π P Q₁ Q₂ m}

lemma memLp_g (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂) :
    MemLp (g Q₁ Q₂ m) 2 (cellLaw π P) := by
  rw [memLp_two_iff_integrable_sq (measurable_g Q₁ Q₂ m).aestronglyMeasurable]
  exact integrable_cell fun x => (memLp_est m hπ hA3 x).integrable_sq

lemma integrable_g (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂) :
    Integrable (g Q₁ Q₂ m) (cellLaw π P) :=
  (memLp_g hπ hA3).integrable (by norm_num)

lemma integral_g (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂) :
    ∫ p, g Q₁ Q₂ m p ∂(cellLaw π P) = LambdaBar π P Q₁ Q₂ := by
  rw [integral_cell fun x => (memLp_est m hπ hA3 x).integrable (by norm_num)]
  simp only [g]
  simp_rw [integral_est hm hπ hA3]
  rfl

lemma integral_g_sq (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂) :
    ∫ p, g Q₁ Q₂ m p ^ 2 ∂(cellLaw π P) =
      ∑ x, (π x).toReal * ((m x : ℝ)⁻¹ * Vx P Q₁ Q₂ x + Lambda P Q₁ Q₂ x ^ 2) := by
  rw [integral_cell (φ := fun p => g Q₁ Q₂ m p ^ 2)
    fun x => (memLp_est m hπ hA3 x).integrable_sq]
  simp only [g]
  simp_rw [integral_est_sq hm hπ hA3]

lemma variance_Lambda :
    Var[Lambda P Q₁ Q₂; π.toMeasure] =
      ∑ x, (π x).toReal * Lambda P Q₁ Q₂ x ^ 2 - LambdaBar π P Q₁ Q₂ ^ 2 := by
  have hL : MemLp (Lambda P Q₁ Q₂) 2 π.toMeasure := by
    rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable]
    exact Integrable.of_finite
  rw [variance_eq_sub hL, PMF.integral_eq_sum, PMF.integral_eq_sum]
  simp [LambdaBar, smul_eq_mul]

lemma variance_g (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂) :
    Var[g Q₁ Q₂ m; cellLaw π P] = sigmaSq π P Q₁ Q₂ m := by
  rw [variance_eq_sub (memLp_g hπ hA3)]
  simp only [Pi.pow_apply]
  rw [integral_g_sq hm hπ hA3, integral_g hm hπ hA3, sigmaSq, variance_Lambda]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-! ### Transfer to the sample space -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s : ℕ → Ω → X} {y : ℕ → ℕ → Ω → Y}

/-- The `i`-th cell. -/
def cell (s : ℕ → Ω → X) (y : ℕ → ℕ → Ω → Y) (i : ℕ) (ω : Ω) : X × (ℕ → Y) :=
  (s i ω, fun j => y i j ω)

lemma measurable_cell (hS : IsSamplingModel μ π P s y) (i : ℕ) : Measurable (cell s y i) :=
  (hS.measurable_s i).prodMk (measurable_pi_lambda _ fun j => hS.measurable_y i j)

lemma map_cell (hS : IsSamplingModel μ π P s y) (i : ℕ) : μ.map (cell s y i) = cellLaw π P :=
  hS.law i

lemma lambdaHat_eq (i : ℕ) : LambdaHat Q₁ Q₂ m s y i = g Q₁ Q₂ m ∘ cell s y i := rfl

lemma memLp_lambdaHat (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂)
    (hS : IsSamplingModel μ π P s y) (i : ℕ) : MemLp (LambdaHat Q₁ Q₂ m s y i) 2 μ := by
  rw [lambdaHat_eq, ← memLp_map_measure_iff (by rw [map_cell hS]; exact
    (measurable_g Q₁ Q₂ m).aestronglyMeasurable) (measurable_cell hS i).aemeasurable, map_cell hS]
  exact memLp_g hπ hA3

lemma integrable_lambdaHat (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂)
    (hS : IsSamplingModel μ π P s y) (i : ℕ) : Integrable (LambdaHat Q₁ Q₂ m s y i) μ :=
  (memLp_lambdaHat hπ hA3 hS i).integrable (by norm_num)

lemma integral_lambdaHat (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π)
    (hA3 : Assumption3 π P Q₁ Q₂) (hS : IsSamplingModel μ π P s y) (i : ℕ) :
    ∫ ω, LambdaHat Q₁ Q₂ m s y i ω ∂μ = LambdaBar π P Q₁ Q₂ := by
  rw [lambdaHat_eq, ← integral_g hm hπ hA3, ← map_cell hS i,
    integral_map (measurable_cell hS i).aemeasurable]
  · rfl
  · rw [map_cell hS]; exact (measurable_g Q₁ Q₂ m).aestronglyMeasurable

lemma variance_lambdaHat (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π)
    (hA3 : Assumption3 π P Q₁ Q₂) (hS : IsSamplingModel μ π P s y) (i : ℕ) :
    Var[LambdaHat Q₁ Q₂ m s y i; μ] = sigmaSq π P Q₁ Q₂ m := by
  rw [lambdaHat_eq, ← variance_map (by rw [map_cell hS]; exact
    (measurable_g Q₁ Q₂ m).aemeasurable) (measurable_cell hS i).aemeasurable, map_cell hS]
  exact variance_g hm hπ hA3

lemma iIndepFun_lambdaHat (hS : IsSamplingModel μ π P s y) :
    iIndepFun (fun i => LambdaHat Q₁ Q₂ m s y i) μ :=
  hS.iIndep.comp (fun _ => g Q₁ Q₂ m) fun _ => measurable_g Q₁ Q₂ m

lemma identDistrib_lambdaHat (hS : IsSamplingModel μ π P s y) (i : ℕ) :
    IdentDistrib (LambdaHat Q₁ Q₂ m s y i) (LambdaHat Q₁ Q₂ m s y 0) μ μ := by
  have h : IdentDistrib (cell s y i) (cell s y 0) μ μ :=
    ⟨(measurable_cell hS i).aemeasurable, (measurable_cell hS 0).aemeasurable,
      by rw [map_cell hS, map_cell hS]⟩
  exact h.comp (measurable_g Q₁ Q₂ m)

theorem variance_decomposition
    (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂)
    (hS : IsSamplingModel μ π P s y) :
    iIndepFun (fun i => LambdaHat Q₁ Q₂ m s y i) μ ∧
    (∀ i, IdentDistrib (LambdaHat Q₁ Q₂ m s y i) (LambdaHat Q₁ Q₂ m s y 0) μ μ) ∧
    (∀ x, evariance (logRatio Q₁ Q₂ x) (P x).toMeasure < ∞) ∧
    (∀ i, evariance (LambdaHat Q₁ Q₂ m s y i) μ < ∞ ∧
      variance (LambdaHat Q₁ Q₂ m s y i) μ = sigmaSq π P Q₁ Q₂ m) :=
  ⟨iIndepFun_lambdaHat hS, identDistrib_lambdaHat hS,
    fun x => evariance_lt_top (memLp_logRatio π P Q₁ Q₂ hπ hA3 x),
    fun i => ⟨evariance_lt_top (memLp_lambdaHat hπ hA3 hS i), variance_lambdaHat hm hπ hA3 hS i⟩⟩


/-! ### Conditional unbiasedness -/

lemma integrable_comp_s (hS : IsSamplingModel μ π P s y) (h : X → ℝ) (i : ℕ) :
    Integrable (fun ω => h (s i ω)) μ :=
  (Integrable.of_finite (μ := μ.map (s i)) (f := h)).comp_measurable (hS.measurable_s i)

lemma integrable_w_mul (hS : IsSamplingModel μ π P s y) (w : X → ℝ) (i : ℕ) {F : Ω → ℝ}
    (hF : Integrable F μ) : Integrable (fun ω => w (s i ω) * F ω) μ :=
  hF.bdd_mul (c := ∑ x, ‖w x‖) (Measurable.of_discrete.comp (hS.measurable_s i)).aestronglyMeasurable
    (ae_of_all _ fun ω => Finset.single_le_sum (f := fun x => ‖w x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ _))

/-- The key identity: `E[w(s_i) Λ̂_{s_i}] = E[w(s_i) Λ(s_i)]` for every weight `w`. -/
lemma integral_w_mul_lambdaHat (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π)
    (hA3 : Assumption3 π P Q₁ Q₂) (hS : IsSamplingModel μ π P s y) (w : X → ℝ) (i : ℕ) :
    ∫ ω, w (s i ω) * LambdaHat Q₁ Q₂ m s y i ω ∂μ =
      ∫ ω, w (s i ω) * Lambda P Q₁ Q₂ (s i ω) ∂μ := by
  have h1 : ∫ ω, w (s i ω) * LambdaHat Q₁ Q₂ m s y i ω ∂μ =
      ∫ p, w p.1 * g Q₁ Q₂ m p ∂(cellLaw π P) := by
    rw [← map_cell hS i, integral_map (measurable_cell hS i).aemeasurable]
    · rfl
    · rw [map_cell hS]
      exact (((Measurable.of_discrete (f := w)).comp measurable_fst).mul
        (measurable_g Q₁ Q₂ m)).aestronglyMeasurable
  have h2 : ∫ ω, w (s i ω) * Lambda P Q₁ Q₂ (s i ω) ∂μ =
      ∫ p, w p.1 * Lambda P Q₁ Q₂ p.1 ∂(cellLaw π P) := by
    rw [← map_cell hS i, integral_map (measurable_cell hS i).aemeasurable]
    · rfl
    · exact ((Measurable.of_discrete (f := fun x => w x * Lambda P Q₁ Q₂ x)).comp
        measurable_fst).aestronglyMeasurable
  rw [h1, h2, integral_cell (φ := fun p => w p.1 * g Q₁ Q₂ m p),
    integral_cell (φ := fun p => w p.1 * Lambda P Q₁ Q₂ p.1)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [g]
    rw [integral_const_mul, integral_est hm hπ hA3, integral_const]
    simp
  · intro x; exact integrable_const (μ := ν P x) (w x * Lambda P Q₁ Q₂ x)
  · intro x; exact ((memLp_est m hπ hA3 x).integrable (by norm_num)).const_mul (w x)

lemma condExp_lambdaHat (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π)
    (hA3 : Assumption3 π P Q₁ Q₂) (hS : IsSamplingModel μ π P s y) (i : ℕ) :
    μ[LambdaHat Q₁ Q₂ m s y i | MeasurableSpace.comap (s i) inferInstance]
      =ᵐ[μ] fun ω => Lambda P Q₁ Q₂ (s i ω) := by
  have hle : MeasurableSpace.comap (s i) inferInstance ≤ ‹MeasurableSpace Ω› :=
    (hS.measurable_s i).comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle (integrable_lambdaHat hπ hA3 hS i)
    (fun B _ _ => (integrable_comp_s hS _ i).integrableOn) ?_ ?_).symm
  · intro B hB _
    obtain ⟨A, hA, rfl⟩ := hB
    have hmeas : MeasurableSet (s i ⁻¹' A) := hS.measurable_s i hA
    have hind : ∀ F : Ω → ℝ, (s i ⁻¹' A).indicator F = fun ω => A.indicator 1 (s i ω) * F ω := by
      intro F; ext ω; by_cases h : s i ω ∈ A <;> simp [h]
    rw [← integral_indicator hmeas, ← integral_indicator hmeas, hind, hind]
    exact (integral_w_mul_lambdaHat hm hπ hA3 hS _ i).symm
  · exact ((Measurable.of_discrete (f := Lambda P Q₁ Q₂)).comp
      (comap_measurable (s i))).aestronglyMeasurable

open Classical in
/-- The atom `{(s_0, …, s_{n-1}) = v}` and the independence factorization. -/
lemma integral_atom (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π)
    (hA3 : Assumption3 π P Q₁ Q₂) (hS : IsSamplingModel μ π P s y) (n i : ℕ) (hi : i < n)
    (v : Fin n → X) :
    ∫ ω, (if (fun k : Fin n => s k ω) = v then (1 : ℝ) else 0) * LambdaHat Q₁ Q₂ m s y i ω ∂μ =
      ∫ ω, (if (fun k : Fin n => s k ω) = v then (1 : ℝ) else 0) * Lambda P Q₁ Q₂ (s i ω) ∂μ := by
  classical
  set i' : Fin n := ⟨i, hi⟩ with hi'
  set T : Finset (Fin n) := Finset.univ.erase i' with hT
  have hind : iIndepFun (fun k : Fin n => cell s y k) μ := hS.iIndep.precomp Fin.val_injective
  have hUV := hind.indepFun_finset T {i'} (by simp [T]) (fun k => measurable_cell hS k)
  let R : (T → X × (ℕ → Y)) → ℝ := fun u => ∏ k : T, if (u k).1 = v k then 1 else 0
  have hR : Measurable R := by
    refine Finset.measurable_prod _ fun k _ => ?_
    exact (Measurable.of_discrete (f := fun x : X => if x = v k then (1 : ℝ) else 0)).comp
      (measurable_fst.comp (measurable_pi_apply k))
  let ev : (({i'} : Finset (Fin n)) → X × (ℕ → Y)) → X × (ℕ → Y) :=
    fun u => u ⟨i', Finset.mem_singleton_self _⟩
  have hev : Measurable ev := measurable_pi_apply _
  -- factorization for any measurable function `ψ` of the `i`-th cell
  have hfac : ∀ ψ : X × (ℕ → Y) → ℝ, Measurable ψ →
      ∫ ω, (if (fun k : Fin n => s k ω) = v then (1 : ℝ) else 0) * ψ (cell s y i ω) ∂μ =
        (∫ ω, R (fun k : T => cell s y k ω) ∂μ) *
          ∫ ω, (if s i ω = v i' then (1 : ℝ) else 0) * ψ (cell s y i ω) ∂μ := by
    intro ψ hψ
    let ψ' : X × (ℕ → Y) → ℝ := fun c => (if c.1 = v i' then (1 : ℝ) else 0) * ψ c
    have hψ' : Measurable ψ' :=
      ((Measurable.of_discrete (f := fun x : X => if x = v i' then (1 : ℝ) else 0)).comp
        measurable_fst).mul hψ
    have hI := hUV.comp hR (hψ'.comp hev)
    have key := hI.integral_fun_mul_eq_mul_integral
      (hR.comp (measurable_pi_lambda _ fun k => measurable_cell hS k)).aestronglyMeasurable
      ((hψ'.comp hev).comp (measurable_pi_lambda _ fun k => measurable_cell hS k)).aestronglyMeasurable
    have eq_fun : (fun ω => (if (fun k : Fin n => s k ω) = v then (1 : ℝ) else 0) *
        ψ (cell s y i ω)) = fun ω => (R ∘ fun a (k : T) => cell s y (k : Fin n) a) ω *
          ((ψ' ∘ ev) ∘ fun a (k : ({i'} : Finset (Fin n))) => cell s y (k : Fin n) a) ω := by
      funext ω
      simp only [Function.comp, R, ψ', ev, cell]
      have hprod : (if (fun k : Fin n => s k ω) = v then (1 : ℝ) else 0) =
          ∏ k : Fin n, if s k ω = v k then (1 : ℝ) else 0 := by
        rw [Finset.prod_boole]; simp [funext_iff]
      rw [hprod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i'),
        ← Finset.prod_coe_sort]
      ring
    rw [eq_fun, key]
    rfl
  refine Eq.trans (hfac (g Q₁ Q₂ m) (measurable_g Q₁ Q₂ m)) ?_
  refine Eq.trans ?_ (hfac (fun p => Lambda P Q₁ Q₂ p.1)
    ((Measurable.of_discrete (f := Lambda P Q₁ Q₂)).comp measurable_fst)).symm
  congr 1
  exact integral_w_mul_lambdaHat hm hπ hA3 hS (fun x => if x = v i' then (1 : ℝ) else 0) i


open Classical in
lemma setIntegral_G (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π)
    (hA3 : Assumption3 π P Q₁ Q₂) (hS : IsSamplingModel μ π P s y) (n i : ℕ) (hi : i < n)
    (B : Set Ω)
    (hB : MeasurableSet[⨆ k ∈ Finset.range n, MeasurableSpace.comap (s k) inferInstance] B) :
    ∫ ω in B, Lambda P Q₁ Q₂ (s i ω) ∂μ = ∫ ω in B, LambdaHat Q₁ Q₂ m s y i ω ∂μ := by
  let S : Ω → (Fin n → X) := fun ω k => s k ω
  have hSm : Measurable S := measurable_pi_lambda _ fun k => hS.measurable_s k
  have hGS : (⨆ k ∈ Finset.range n, MeasurableSpace.comap (s k) (inferInstance : MeasurableSpace X))
      ≤ MeasurableSpace.comap S inferInstance := by
    refine iSup₂_le fun k hk => ?_
    have : s k = (fun v : Fin n → X => v ⟨k, Finset.mem_range.1 hk⟩) ∘ S := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  obtain ⟨A, hA, rfl⟩ := hGS _ hB
  have hmeas : MeasurableSet (S ⁻¹' A) := hSm hA
  have hdec : ∀ F : Ω → ℝ, (S ⁻¹' A).indicator F = fun ω => ∑ v : Fin n → X,
      A.indicator 1 v * ((if S ω = v then (1 : ℝ) else 0) * F ω) := by
    intro F; ext ω
    rw [Finset.sum_eq_single (S ω)]
    · by_cases h : S ω ∈ A <;> simp [h]
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hatom_int : ∀ (F : Ω → ℝ), Integrable F μ → ∀ v : Fin n → X,
      Integrable (fun ω => A.indicator 1 v * ((if S ω = v then (1 : ℝ) else 0) * F ω)) μ := by
    intro F hF v
    refine (hF.bdd_mul (c := 1) ((Measurable.of_discrete
      (f := fun u : Fin n → X => if u = v then (1 : ℝ) else 0)).comp hSm).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)).const_mul _
    simp only [Function.comp]
    split_ifs <;> simp
  rw [← integral_indicator hmeas, ← integral_indicator hmeas, hdec, hdec,
    integral_finsetSum _ fun v _ => hatom_int _ (integrable_comp_s hS _ i) v,
    integral_finsetSum _ fun v _ => hatom_int _ (integrable_lambdaHat hπ hA3 hS i) v]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [integral_const_mul, integral_const_mul]
  congr 1
  exact (integral_atom hm hπ hA3 hS n i hi v).symm

theorem conditional_unbiasedness (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π)
    (hA3 : Assumption3 π P Q₁ Q₂) (hS : IsSamplingModel μ π P s y) :
    (∀ i, Integrable (LambdaHat Q₁ Q₂ m s y i) μ ∧
      μ[LambdaHat Q₁ Q₂ m s y i | MeasurableSpace.comap (s i) inferInstance]
        =ᵐ[μ] fun ω => Lambda P Q₁ Q₂ (s i ω)) ∧
    (∀ n, 1 ≤ n → Integrable (LambdaBarS Q₁ Q₂ m s y n) μ ∧
      μ[LambdaBarS Q₁ Q₂ m s y n | ⨆ i ∈ Finset.range n, MeasurableSpace.comap (s i) inferInstance]
        =ᵐ[μ] fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Lambda P Q₁ Q₂ (s i ω)) := by
  refine ⟨fun i => ⟨integrable_lambdaHat hπ hA3 hS i, condExp_lambdaHat hm hπ hA3 hS i⟩,
    fun n _ => ?_⟩
  have hint : Integrable (LambdaBarS Q₁ Q₂ m s y n) μ :=
    (integrable_finsetSum _ fun i _ => integrable_lambdaHat hπ hA3 hS i).const_mul _
  refine ⟨hint, ?_⟩
  have hle : (⨆ i ∈ Finset.range n, MeasurableSpace.comap (s i) (inferInstance : MeasurableSpace X))
      ≤ ‹MeasurableSpace Ω› :=
    iSup₂_le fun i _ => (hS.measurable_s i).comap_le
  have hgint : Integrable (fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Lambda P Q₁ Q₂ (s i ω)) μ :=
    (integrable_finsetSum _ fun i _ => integrable_comp_s hS _ i).const_mul _
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hint (fun B _ _ => hgint.integrableOn)
    ?_ ?_).symm
  · intro B hB _
    show ∫ ω in B, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Lambda P Q₁ Q₂ (s i ω) ∂μ =
      ∫ ω in B, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, LambdaHat Q₁ Q₂ m s y i ω ∂μ
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => (integrable_comp_s hS _ i).integrableOn,
      integral_finsetSum _ fun i _ => (integrable_lambdaHat hπ hA3 hS i).integrableOn]
    congr 1
    exact Finset.sum_congr rfl fun i hi =>
      setIntegral_G hm hπ hA3 hS n i (Finset.mem_range.1 hi) B hB
  · refine (Measurable.const_mul (Finset.measurable_sum _ fun i hi => ?_) _).aestronglyMeasurable
    exact (Measurable.of_discrete (f := Lambda P Q₁ Q₂)).comp ((comap_measurable (s i)).mono
      (le_iSup₂ (f := fun i (_ : i ∈ Finset.range n) =>
        MeasurableSpace.comap (s i) (inferInstance : MeasurableSpace X)) i hi) le_rfl)

end GeneralSocialAgents.Prop1Aux

open MeasureTheory ProbabilityTheory GeneralSocialAgents
open scoped ENNReal NNReal

theorem solution
    {X Y Ω : Type*} [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Countable Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (π : PMF X) (P Q₁ Q₂ : X → PMF Y) (m : X → ℕ) (s : ℕ → Ω → X) (y : ℕ → ℕ → Ω → Y)
    (hm : ∀ x, 1 ≤ m x) (hπ : FullSupport π) (hA3 : Assumption3 π P Q₁ Q₂)
    (hS : IsSamplingModel μ π P s y) :
    (∀ i, Integrable (LambdaHat Q₁ Q₂ m s y i) μ ∧
      μ[LambdaHat Q₁ Q₂ m s y i | MeasurableSpace.comap (s i) inferInstance]
        =ᵐ[μ] fun ω => Lambda P Q₁ Q₂ (s i ω)) ∧
    (∀ n, 1 ≤ n → Integrable (LambdaBarS Q₁ Q₂ m s y n) μ ∧
      μ[LambdaBarS Q₁ Q₂ m s y n | ⨆ i ∈ Finset.range n, MeasurableSpace.comap (s i) inferInstance]
        =ᵐ[μ] fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Lambda P Q₁ Q₂ (s i ω)) :=
  Prop1Aux.conditional_unbiasedness hm hπ hA3 hS
