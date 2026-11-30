-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.lemma_A_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:49:38.968468+00:00
-- url     : https://prove2.me/submissions/f2bdc910-9303-4488-b928-98942606c20c

import Theorems.hex_49.hex_5b.Thm_ParallelDiffusionLB_NearIsotropic_infra_smoothLaw_density
import Theorems.hex_5d.hex_12.Thm_ParallelDiffusionLB_NearIsotropic_infra_score_uniform
import Theorems.hex_c7.hex_5e.Thm_ParallelDiffusionLB_NearIsotropic_infra_uniform_laws
import Theorems.hex_24.hex_11.Thm_ParallelDiffusionLB_NearIsotropic_infra_klDiv_blockLaw

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace F6
open ParallelDiffusionLB.NearIsotropic

variable {m : ℕ}

lemma gd_pos (t : ℝ) (ht : 0 < t) (v : E m) : 0 < gaussianDensity m t v := by
  unfold gaussianDensity
  have : 0 < Real.sqrt (2 * Real.pi) * t := by positivity
  positivity

lemma gd_cont (t : ℝ) : Continuous (fun v : E m => gaussianDensity m t v) := by
  unfold gaussianDensity; fun_prop

lemma uniformFinset_singleton (c : E m) : uniformFinset ({c} : Finset (E m)) = Measure.dirac c := by
  simp [uniformFinset]

lemma gauss_law (c : E m) (t : ℝ) (ht : 0 < t) :
    (stdGaussian (E m)).map (fun z => c + t • z) =
      volume.withDensity (fun x => ENNReal.ofReal (gaussianDensity m t (x - c))) := by
  obtain ⟨h1, h2⟩ := infra_smoothLaw_density ({c} : Finset (E m)) t ht
  have e1 : smoothLaw (uniformFinset ({c} : Finset (E m))) t =
      (stdGaussian (E m)).map (fun z => c + t • z) := by
    rw [smoothLaw, uniformFinset_singleton, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [← e1, h1]
  congr 1; funext x; rw [h2]; simp

lemma gauss_integral (c : E m) (t : ℝ) (ht : 0 < t) (F : E m → ℝ) (hF : Continuous F) :
    ∫ x, gaussianDensity m t (x - c) * F x = ∫ z, F (c + t • z) ∂(stdGaussian (E m)) := by
  have hm : Measurable (fun x : E m => ENNReal.ofReal (gaussianDensity m t (x - c))) := by
    apply ENNReal.measurable_ofReal.comp; exact ((gd_cont t).comp (continuous_id.sub continuous_const)).measurable
  rw [← integral_map (by fun_prop) hF.aestronglyMeasurable, gauss_law c t ht,
    integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext x
  rw [ENNReal.toReal_ofReal (gd_pos t ht _).le, smul_eq_mul]

lemma gauss_integrable (c : E m) (t : ℝ) (ht : 0 < t) (F : E m → ℝ) (hF : Continuous F) :
    Integrable (fun x => gaussianDensity m t (x - c) * F x) ↔
      Integrable (fun z => F (c + t • z)) (stdGaussian (E m)) := by
  have hm : Measurable (fun x : E m => ENNReal.ofReal (gaussianDensity m t (x - c))) := by
    apply ENNReal.measurable_ofReal.comp; exact ((gd_cont t).comp (continuous_id.sub continuous_const)).measurable
  have hmap := integrable_map_measure (μ := stdGaussian (E m)) (f := fun z => c + t • z)
    hF.aestronglyMeasurable (by fun_prop)
  rw [show (fun z => F (c + t • z)) = F ∘ (fun z => c + t • z) from rfl, ← hmap, gauss_law c t ht,
    integrable_withDensity_iff_integrable_smul' hm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr; filter_upwards with x
  simp [ENNReal.toReal_ofReal (gd_pos t ht _).le]

lemma std_map_inner (v : E m) :
    (stdGaussian (E m)).map (fun z => ⟪v, z⟫) = gaussianReal 0 (‖v‖ ^ 2).toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (E m)) (innerSL ℝ v)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  convert h using 2
  funext z; simp [innerSL_apply_apply]

lemma std_exp_inner (v : E m) :
    Integrable (fun z => Real.exp ⟪v, z⟫) (stdGaussian (E m)) ∧
    ∫ z, Real.exp ⟪v, z⟫ ∂(stdGaussian (E m)) = Real.exp (‖v‖ ^ 2 / 2) := by
  have hmeas : AEMeasurable (fun z : E m => ⟪v, z⟫) (stdGaussian (E m)) := by fun_prop
  constructor
  · have := integrable_exp_mul_gaussianReal (μ := 0) (v := (‖v‖ ^ 2).toNNReal) 1
    rw [← std_map_inner v] at this
    have h2 := (integrable_map_measure (g := fun x : ℝ => Real.exp x)
      (Real.continuous_exp.aestronglyMeasurable) hmeas).1 (by simpa using this)
    exact h2
  · have h1 : ∫ z, Real.exp ⟪v, z⟫ ∂(stdGaussian (E m)) =
        ∫ x, Real.exp x ∂((stdGaussian (E m)).map (fun z => ⟪v, z⟫)) := by
      rw [integral_map hmeas (by fun_prop)]
    rw [h1, std_map_inner]
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := (‖v‖ ^ 2).toNNReal)) 1
    simp only [mgf, id, one_mul] at this
    rw [this]; congr 1; rw [Real.coe_toNNReal _ (by positivity)]; ring

lemma std_inner (v : E m) :
    Integrable (fun z => ⟪v, z⟫) (stdGaussian (E m)) ∧
    ∫ z, ⟪v, z⟫ ∂(stdGaussian (E m)) = 0 := by
  have := integral_strongDual_stdGaussian (E := E m) (innerSL ℝ v)
  exact ⟨IsGaussian.integrable_dual _ (innerSL ℝ v), by simpa using this⟩


/-! ## Cube, weights, posterior means -/

lemma vertex_injective : Function.Injective (vertex : Cube m → E m) := by
  intro y y' h
  funext i
  have := congrArg (fun v : E m => v i) h
  simp only [vertex] at this
  cases hy : y i <;> cases hy' : y' i <;> simp_all <;> norm_num at this

lemma norm_vertex (y : Cube m) : ‖vertex y‖ = Real.sqrt m := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  have : ∀ i, (vertex y).ofLp i ^ 2 = 1 := by intro i; simp only [vertex]; split_ifs <;> simp
  simp [this]

def W (S : Finset (Cube m)) (t : ℝ) (x : E m) : ℝ := ∑ y ∈ S, gaussianDensity m t (x - vertex y)

def M (S : Finset (Cube m)) (t : ℝ) (x : E m) : E m :=
  (W S t x)⁻¹ • ∑ y ∈ S, gaussianDensity m t (x - vertex y) • vertex y

lemma W_pos (S : Finset (Cube m)) (hS : S.Nonempty) (t : ℝ) (ht : 0 < t) (x : E m) : 0 < W S t x :=
  Finset.sum_pos (fun y _ => gd_pos t ht _) hS

lemma W_cont (S : Finset (Cube m)) (t : ℝ) : Continuous (W S t) := by
  unfold W
  exact continuous_finsetSum _ (fun y _ => (gd_cont t).comp (continuous_id.sub continuous_const))

lemma norm_M_le (S : Finset (Cube m)) (hS : S.Nonempty) (t : ℝ) (ht : 0 < t) (x : E m) :
    ‖M S t x‖ ≤ Real.sqrt m := by
  have hW := W_pos S hS t ht x
  unfold M
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hW, inv_mul_le_iff₀ hW]
  calc ‖∑ y ∈ S, gaussianDensity m t (x - vertex y) • vertex y‖
      ≤ ∑ y ∈ S, ‖gaussianDensity m t (x - vertex y) • vertex y‖ := norm_sum_le _ _
    _ = W S t x * Real.sqrt m := by
      unfold W; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro y _
      rw [norm_smul, norm_vertex, Real.norm_eq_abs, abs_of_pos (gd_pos t ht _)]

lemma M_cont (S : Finset (Cube m)) (hS : S.Nonempty) (t : ℝ) (ht : 0 < t) : Continuous (M S t) := by
  unfold M
  refine Continuous.smul (f := fun x => (W S t x)⁻¹) ?_ ?_
  · exact (W_cont S t).inv₀ (fun x => (W_pos S hS t ht x).ne')
  · apply continuous_finsetSum; intro y _
    exact ((gd_cont t).comp (continuous_id.sub continuous_const)).smul continuous_const

def dummyL : Layout := ⟨1, 1, 0, one_pos, one_pos⟩

lemma codePrior_eq (S : Finset (Cube m)) : codePrior S = uniformFinset (S.image vertex) :=
  (infra_uniform_laws dummyL (fun _ => ∅) (fun _ => 0) m S).1

lemma cubePrior_eq : cubePrior m = uniformFinset ((Finset.univ : Finset (Cube m)).image vertex) :=
  (infra_uniform_laws dummyL (fun _ => ∅) (fun _ => 0) m ∅).2.1

lemma smoothDensity_code (S : Finset (Cube m)) (t : ℝ) (ht : 0 < t) (x : E m) :
    smoothDensity (codePrior S) t x = (S.card : ℝ)⁻¹ * W S t x := by
  rw [codePrior_eq, (infra_smoothLaw_density _ t ht).2 x, Finset.card_image_of_injective _ vertex_injective,
    Finset.sum_image (fun a _ b _ h => vertex_injective h)]
  rfl

lemma card_cube : (Finset.univ : Finset (Cube m)).card = 2 ^ m := by
  simp

lemma smoothDensity_cube (t : ℝ) (ht : 0 < t) (x : E m) :
    smoothDensity (cubePrior m) t x = ((2:ℝ) ^ m)⁻¹ * W Finset.univ t x := by
  rw [cubePrior_eq, (infra_smoothLaw_density _ t ht).2 x, Finset.card_image_of_injective _ vertex_injective,
    Finset.sum_image (fun a _ b _ h => vertex_injective h), card_cube]
  push_cast; rfl

lemma blockLaw_eq (S : Finset (Cube m)) (t : ℝ) (ht : 0 < t) :
    blockLaw S t = volume.withDensity (fun x => ENNReal.ofReal ((S.card : ℝ)⁻¹ * W S t x)) := by
  rw [blockLaw, codePrior_eq, (infra_smoothLaw_density _ t ht).1]
  congr 1; funext x; rw [← codePrior_eq, smoothDensity_code S t ht]

lemma score_code (S : Finset (Cube m)) (hS : S.Nonempty) (t : ℝ) (ht : 0 < t) (x : E m) :
    score (codePrior S) t x = (t ^ 2)⁻¹ • (M S t x - x) := by
  rw [codePrior_eq, (infra_score_uniform _ (hS.image vertex) t ht x).2,
    Finset.sum_image (fun a _ b _ h => vertex_injective h),
    Finset.sum_image (fun a _ b _ h => vertex_injective h)]
  rfl

lemma blockScore_eq (S : Finset (Cube m)) (hS : S.Nonempty) (t : ℝ) (ht : 0 < t) (x : E m) :
    blockScore S t x = (t ^ 2)⁻¹ • (M S t x - x) := score_code S hS t ht x

lemma nullScore_eq (t : ℝ) (ht : 0 < t) (x : E m) :
    nullScore m t x = (t ^ 2)⁻¹ • (M Finset.univ t x - x) := by
  have : cubePrior m = codePrior (Finset.univ : Finset (Cube m)) := by
    rw [cubePrior_eq, codePrior_eq]
  rw [nullScore, this]
  exact score_code _ Finset.univ_nonempty t ht x


/-! ## Completing the square -/

lemma cs_identity (T h τ : ℝ) (hT : 0 < T) (hh : 0 < h) (hτ : τ ^ 2 = T ^ 2 + h) (hτp : 0 < τ)
    (c x w : E m) :
    gaussianDensity m T (w - c) * gaussianDensity m (Real.sqrt h) (x - w) =
      gaussianDensity m τ (x - c) *
        gaussianDensity m (T * Real.sqrt h / τ) (w - ((h / τ ^ 2) • c + (T ^ 2 / τ ^ 2) • x)) := by
  unfold gaussianDensity
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hsh2 : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  have hr : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have pre : (Real.sqrt (2 * Real.pi) * T) ^ (-(m : ℤ)) * (Real.sqrt (2 * Real.pi) * Real.sqrt h) ^ (-(m : ℤ)) =
      (Real.sqrt (2 * Real.pi) * τ) ^ (-(m : ℤ)) *
        (Real.sqrt (2 * Real.pi) * (T * Real.sqrt h / τ)) ^ (-(m : ℤ)) := by
    rw [← mul_zpow, ← mul_zpow]; congr 1; field_simp
  set A := w - c
  set B := x - c
  have e1 : x - w = B - A := by simp [A, B]
  have e2 : w - ((h / τ ^ 2) • c + (T ^ 2 / τ ^ 2) • x) = A - (T ^ 2 / τ ^ 2) • B := by
    simp only [A, B, smul_sub]
    have : (h / τ ^ 2) • c = c - (T ^ 2 / τ ^ 2) • c := by
      rw [eq_sub_iff_add_eq, ← add_smul]
      have : h / τ ^ 2 + T ^ 2 / τ ^ 2 = 1 := by rw [hτ]; field_simp; ring
      rw [this, one_smul]
    rw [this]; abel
  rw [e1, e2]
  have n1 : ‖B - A‖ ^ 2 = ‖B‖ ^ 2 - 2 * ⟪B, A⟫ + ‖A‖ ^ 2 := norm_sub_sq_real B A
  have n2 : ‖A - (T ^ 2 / τ ^ 2) • B‖ ^ 2 =
      ‖A‖ ^ 2 - 2 * ((T ^ 2 / τ ^ 2) * ⟪B, A⟫) + (T ^ 2 / τ ^ 2) ^ 2 * ‖B‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm]
  have key : -‖A‖ ^ 2 / (2 * T ^ 2) + -(‖B‖ ^ 2 - 2 * ⟪B, A⟫ + ‖A‖ ^ 2) / (2 * Real.sqrt h ^ 2) =
      -‖B‖ ^ 2 / (2 * τ ^ 2) +
        -(‖A‖ ^ 2 - 2 * ((T ^ 2 / τ ^ 2) * ⟪B, A⟫) + (T ^ 2 / τ ^ 2) ^ 2 * ‖B‖ ^ 2) /
          (2 * (T * Real.sqrt h / τ) ^ 2) := by
    have hs2 : (T * Real.sqrt h / τ) ^ 2 = T ^ 2 * h / τ ^ 2 := by rw [div_pow, mul_pow, hsh2]
    rw [hs2, hsh2, hτ]
    have : 0 < T ^ 2 + h := by positivity
    field_simp
    ring
  calc _ = ((Real.sqrt (2 * Real.pi) * T) ^ (-(m : ℤ)) *
        (Real.sqrt (2 * Real.pi) * Real.sqrt h) ^ (-(m : ℤ))) *
        Real.exp (-‖A‖ ^ 2 / (2 * T ^ 2) + -‖B - A‖ ^ 2 / (2 * Real.sqrt h ^ 2)) := by
          rw [Real.exp_add]; ring
    _ = _ := by
      rw [pre, n1, key, Real.exp_add, n2]; ring


/-! ## Finite Hoeffding lemma -/

lemma hoeff_finite {ι : Type*} [Fintype ι] (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i) (hs : ∑ i, π i = 1)
    (X : ι → ℝ) (B : ℝ) (hB : ∀ i, |X i| ≤ B) :
    ∑ i, π i * Real.exp (X i) ≤ Real.exp (∑ i, π i * X i + B ^ 2 / 2) := by
  classical
  letI : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  set μ : Measure ι := ∑ i, ENNReal.ofReal (π i) • Measure.dirac i with hμ
  have hint : ∀ f : ι → ℝ, ∫ i, f i ∂μ = ∑ i, π i * f i := by
    intro f
    rw [hμ, integral_finsetSum_measure]
    · apply Finset.sum_congr rfl; intro i _
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hπ i), smul_eq_mul]
    · intro i _; exact Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
  haveI : IsProbabilityMeasure μ := by
    constructor
    rw [hμ, Measure.coe_finsetSum, Finset.sum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hπ i), hs, ENNReal.ofReal_one]
  have hne : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h; simp at hs
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (Classical.arbitrary ι))
  set mean := ∑ i, π i * X i
  have hmean : ∫ i, X i ∂μ = mean := hint X
  have hH := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero (μ := μ)
    (X := fun i => X i - mean) (a := -B - mean) (b := B - mean) (t := 1)
    (Measurable.of_discrete).aemeasurable
    (Filter.Eventually.of_forall fun i => ⟨by linarith [(abs_le.1 (hB i)).1], by linarith [(abs_le.1 (hB i)).2]⟩)
    (by rw [integral_sub (Integrable.of_finite) (integrable_const _), hmean]; simp) one_pos
  rw [mgf, hint] at hH
  have e : ((‖B - mean - (-B - mean)‖₊ : NNReal) : ℝ) / 2 = B := by
    simp only [coe_nnnorm, Real.norm_eq_abs, show B - mean - (-B - mean) = 2 * B by ring,
      abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * B)]; ring
  rw [e] at hH
  simp only [one_mul, one_pow, mul_one] at hH
  calc ∑ i, π i * Real.exp (X i) = Real.exp mean * ∑ i, π i * Real.exp (X i - mean) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        rw [Real.exp_sub]; field_simp
    _ ≤ Real.exp mean * Real.exp (B ^ 2 / 2) := by gcongr
    _ = _ := by rw [← Real.exp_add]


/-! ## Densities -/

def pr (S : Finset (Cube m)) (t : ℝ) (x : E m) : ℝ := (S.card : ℝ)⁻¹ * W S t x

def rr (S : Finset (Cube m)) (T : ℝ) (w : E m) : ℝ := (S.card : ℝ)⁻¹ * ∑ y ∈ S, likelihood T y w

lemma pr_pos (S : Finset (Cube m)) (hS : S.Nonempty) (t : ℝ) (ht : 0 < t) (x : E m) : 0 < pr S t x := by
  unfold pr; have := W_pos S hS t ht x; have : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  positivity

lemma pr_cont (S : Finset (Cube m)) (t : ℝ) : Continuous (pr S t) :=
  continuous_const.mul (W_cont S t)

lemma codePrior_univ : codePrior (Finset.univ : Finset (Cube m)) = cubePrior m := by
  rw [cubePrior_eq, codePrior_eq]

lemma rr_eq (S : Finset (Cube m)) (T : ℝ) (hT : 0 < T) (w : E m) :
    rr S T w = pr S T w / pr Finset.univ T w := by
  unfold rr pr likelihood
  rw [← codePrior_univ, smoothDensity_code _ T hT]
  rw [← Finset.sum_div]; unfold W; ring

lemma rr_pos (S : Finset (Cube m)) (hS : S.Nonempty) (T : ℝ) (hT : 0 < T) (w : E m) : 0 < rr S T w := by
  rw [rr_eq S T hT]; exact div_pos (pr_pos S hS T hT w) (pr_pos _ Finset.univ_nonempty T hT w)

lemma rr_cont (S : Finset (Cube m)) (T : ℝ) (hT : 0 < T) : Continuous (rr S T) := by
  have : rr S T = fun w => pr S T w / pr Finset.univ T w := funext (rr_eq S T hT)
  rw [this]
  exact (pr_cont S T).div (pr_cont _ T) (fun w => (pr_pos _ Finset.univ_nonempty T hT w).ne')

lemma gd_integral_one (t : ℝ) (ht : 0 < t) (c : E m) : ∫ x, gaussianDensity m t (x - c) = 1 := by
  have := gauss_integral c t ht (fun _ => (1:ℝ)) continuous_const
  simpa using this

lemma gd_integrable (t : ℝ) (ht : 0 < t) (c : E m) : Integrable (fun x => gaussianDensity m t (x - c)) := by
  have := (gauss_integrable c t ht (fun _ => (1:ℝ)) continuous_const).2 (integrable_const _)
  simpa using this

lemma pr_integrable (S : Finset (Cube m)) (t : ℝ) (ht : 0 < t) : Integrable (pr S t) := by
  unfold pr W
  exact (integrable_finsetSum _ (fun y _ => gd_integrable t ht _)).const_mul _

lemma pr_integral (S : Finset (Cube m)) (hS : S.Nonempty) (t : ℝ) (ht : 0 < t) : ∫ x, pr S t x = 1 := by
  unfold pr W
  rw [integral_const_mul, integral_finsetSum _ (fun y _ => gd_integrable t ht _)]
  simp only [gd_integral_one t ht, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  field_simp


/-! ## Mixture integrals in the noise variable -/

lemma mix_integral (S' : Finset (Cube m)) (α τ s : ℝ) (hs : 0 < s) (x : E m) (cp : Cube m → E m)
    (g : E m → ℝ) (hg : Continuous g)
    (hint : ∀ y ∈ S', Integrable (fun z => g (cp y + s • z)) (stdGaussian (E m))) :
    Integrable (fun w => α * ∑ y ∈ S', gaussianDensity m τ (x - vertex y) *
        gaussianDensity m s (w - cp y) * g w) ∧
    ∫ w, α * ∑ y ∈ S', gaussianDensity m τ (x - vertex y) * gaussianDensity m s (w - cp y) * g w =
      α * ∑ y ∈ S', gaussianDensity m τ (x - vertex y) *
        ∫ z, g (cp y + s • z) ∂(stdGaussian (E m)) := by
  have hi : ∀ y ∈ S', Integrable (fun w => gaussianDensity m τ (x - vertex y) *
      gaussianDensity m s (w - cp y) * g w) := by
    intro y hy
    have := ((gauss_integrable (cp y) s hs g hg).2 (hint y hy)).const_mul (gaussianDensity m τ (x - vertex y))
    simpa [mul_assoc] using this
  refine ⟨(integrable_finsetSum _ hi).const_mul α, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ hi]
  congr 1; apply Finset.sum_congr rfl; intro y _
  simp_rw [mul_assoc]
  rw [integral_const_mul, gauss_integral (cp y) s hs g hg]

lemma jS_eq (S : Finset (Cube m)) (T h τ : ℝ) (hT : 0 < T) (hh : 0 < h) (hτ : τ ^ 2 = T ^ 2 + h)
    (hτp : 0 < τ) (x w : E m) :
    pr S T w * gaussianDensity m (Real.sqrt h) (x - w) =
      (S.card : ℝ)⁻¹ * ∑ y ∈ S, gaussianDensity m τ (x - vertex y) *
        gaussianDensity m (T * Real.sqrt h / τ) (w - ((h / τ ^ 2) • vertex y + (T ^ 2 / τ ^ 2) • x)) := by
  unfold pr W
  rw [mul_assoc, Finset.sum_mul]
  congr 1; apply Finset.sum_congr rfl; intro y _
  exact cs_identity T h τ hT hh hτ hτp (vertex y) x w

/-- Gaussian integrals of the affine test function and its exponential. -/
lemma std_affine (c u : E m) (s L : ℝ) :
    Integrable (fun z => ⟪u, c + s • z⟫ - L) (stdGaussian (E m)) ∧
    ∫ z, (⟪u, c + s • z⟫ - L) ∂(stdGaussian (E m)) = ⟪u, c⟫ - L := by
  have h1 : (fun z : E m => ⟪u, c + s • z⟫ - L) = fun z => (⟪u, c⟫ - L) + ⟪s • u, z⟫ := by
    funext z; rw [inner_add_right, inner_smul_right, inner_smul_left]; simp; ring
  obtain ⟨hi, hz⟩ := std_inner (s • u)
  rw [h1]
  refine ⟨(integrable_const _).add hi, ?_⟩
  rw [integral_add (integrable_const _) hi, hz]; simp

lemma std_affine_exp (c u : E m) (s L : ℝ) :
    Integrable (fun z => Real.exp (⟪u, c + s • z⟫ - L)) (stdGaussian (E m)) ∧
    ∫ z, Real.exp (⟪u, c + s • z⟫ - L) ∂(stdGaussian (E m)) =
      Real.exp (⟪u, c⟫ - L + s ^ 2 * ‖u‖ ^ 2 / 2) := by
  have h1 : (fun z : E m => Real.exp (⟪u, c + s • z⟫ - L)) =
      fun z => Real.exp (⟪u, c⟫ - L) * Real.exp ⟪s • u, z⟫ := by
    funext z; rw [← Real.exp_add, inner_add_right, inner_smul_right, inner_smul_left]; simp; ring_nf
  obtain ⟨hi, hz⟩ := std_exp_inner (s • u)
  rw [h1]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, hz, ← Real.exp_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  try ring_nf


/-! ## The log-partition bound (Hoeffding) and the posterior-mean algebra -/

def Z0 (τ a κ : ℝ) (u x : E m) : ℝ :=
  ∑ y : Cube m, (gaussianDensity m τ (x - vertex y) / W Finset.univ τ x) *
    Real.exp ⟪u, a • vertex y + κ • x⟫

lemma Z0_pos (τ a κ : ℝ) (hτ : 0 < τ) (u x : E m) : 0 < Z0 τ a κ u x := by
  unfold Z0
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro y _
  have := W_pos _ Finset.univ_nonempty τ hτ x
  have := gd_pos τ hτ (x - vertex y)
  positivity

lemma inner_M (S : Finset (Cube m)) (t : ℝ) (u x : E m) :
    ⟪u, M S t x⟫ = (W S t x)⁻¹ * ∑ y ∈ S, gaussianDensity m t (x - vertex y) * ⟪u, vertex y⟫ := by
  unfold M; rw [inner_smul_right, inner_sum]; simp_rw [inner_smul_right]

lemma log_Z0_le (τ a κ s : ℝ) (hτ : 0 < τ) (ha : 0 ≤ a) (u x : E m) :
    Real.log (Z0 τ a κ u x) + s ^ 2 * ‖u‖ ^ 2 / 2 ≤
      ⟪u, a • M Finset.univ τ x + κ • x⟫ + (s ^ 2 + a ^ 2 * m) * ‖u‖ ^ 2 / 2 := by
  have hW := W_pos (Finset.univ : Finset (Cube m)) Finset.univ_nonempty τ hτ x
  set π : Cube m → ℝ := fun y => gaussianDensity m τ (x - vertex y) / W Finset.univ τ x
  have hπ : ∀ y, 0 ≤ π y := fun y => div_nonneg (gd_pos τ hτ _).le hW.le
  have hs : ∑ y, π y = 1 := by
    simp only [π]; rw [← Finset.sum_div]; exact div_self hW.ne'
  have hB : ∀ y, |a * ⟪u, vertex y⟫| ≤ a * ‖u‖ * Real.sqrt m := by
    intro y
    rw [abs_mul, abs_of_nonneg ha, mul_assoc]
    gcongr
    calc |⟪u, vertex y⟫| ≤ ‖u‖ * ‖vertex y‖ := abs_real_inner_le_norm _ _
      _ = _ := by rw [norm_vertex]
  have hH := hoeff_finite π hπ hs (fun y => a * ⟪u, vertex y⟫) _ hB
  have hZ : Z0 τ a κ u x = Real.exp (κ * ⟪u, x⟫) * ∑ y, π y * Real.exp (a * ⟪u, vertex y⟫) := by
    unfold Z0; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
    rw [inner_add_right, inner_smul_right, inner_smul_right, Real.exp_add]; ring
  have hmean : ∑ y, π y * (a * ⟪u, vertex y⟫) = a * ⟪u, M Finset.univ τ x⟫ := by
    rw [inner_M, Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
    simp only [π]; field_simp
  have hpos : 0 < ∑ y, π y * Real.exp (a * ⟪u, vertex y⟫) := by
    have := Z0_pos τ a κ hτ u x; rw [hZ] at this
    exact pos_of_mul_pos_right this (Real.exp_pos _).le
  rw [hZ, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  have hlog : Real.log (∑ y, π y * Real.exp (a * ⟪u, vertex y⟫)) ≤
      a * ⟪u, M Finset.univ τ x⟫ + (a * ‖u‖ * Real.sqrt m) ^ 2 / 2 := by
    rw [← hmean]; exact (Real.log_le_iff_le_exp hpos).2 hH
  have hsq : (a * ‖u‖ * Real.sqrt m) ^ 2 = a ^ 2 * m * ‖u‖ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]; ring
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  nlinarith [hlog, hsq]

lemma S_side (S : Finset (Cube m)) (hS : S.Nonempty) (τ a κ L : ℝ) (hτ : 0 < τ) (u x : E m) :
    (S.card : ℝ)⁻¹ * ∑ y ∈ S, gaussianDensity m τ (x - vertex y) *
        (⟪u, a • vertex y + κ • x⟫ - L) =
      pr S τ x * (⟪u, a • M S τ x + κ • x⟫ - L) := by
  have hW := W_pos S hS τ hτ x
  unfold pr
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_M]
  rw [mul_assoc]; congr 1
  have : ∑ y ∈ S, gaussianDensity m τ (x - vertex y) * (⟪u, a • vertex y + κ • x⟫ - L) =
      a * ∑ y ∈ S, gaussianDensity m τ (x - vertex y) * ⟪u, vertex y⟫ +
        (κ * ⟪u, x⟫ - L) * W S τ x := by
    unfold W; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
  rw [this]; field_simp; ring


/-! ## The core Donsker–Varadhan estimate -/

theorem core (S : Finset (Cube m)) (hS : S.Nonempty) (T h τ : ℝ) (hT : 0 < T) (hh : 0 < h)
    (hτ : τ ^ 2 = T ^ 2 + h) (hτp : 0 < τ) :
    ∫ x, pr S τ x * (‖(h / τ ^ 2) • (M S τ x - M Finset.univ τ x)‖ ^ 2 /
        (2 * ((T * Real.sqrt h / τ) ^ 2 + (h / τ ^ 2) ^ 2 * m))) ≤
      ∫ w, Real.log (rr S T w) ∂(blockLaw S T) := by
  set s := T * Real.sqrt h / τ with hs_def
  set a := h / τ ^ 2 with ha_def
  set κ := T ^ 2 / τ ^ 2 with hκ_def
  set v := s ^ 2 + a ^ 2 * m with hv_def
  have hsh : 0 < Real.sqrt h := Real.sqrt_pos.2 hh
  have hs : 0 < s := by positivity
  have ha : 0 ≤ a := by positivity
  have hv : 0 < v := by positivity
  set D : E m → E m := fun x => a • (M S τ x - M Finset.univ τ x) with hD
  set u : E m → E m := fun x => v⁻¹ • D x with hu
  set Λ : E m → ℝ := fun x => Real.log (Z0 τ a κ (u x) x) + s ^ 2 * ‖u x‖ ^ 2 / 2 with hΛ
  set G : E m → E m → ℝ := fun x w => ⟪u x, w⟫ - Λ x with hG
  set F : E m × E m → ℝ := fun p =>
    pr S T p.2 * gaussianDensity m (Real.sqrt h) (p.1 - p.2) * Real.log (rr S T p.2) with hF_def
  -- integrability of the log-likelihood ratio
  have hlogint := (infra_klDiv_blockLaw S hS T hT).1
  have hdensm : Measurable (fun x : E m => ENNReal.ofReal ((S.card : ℝ)⁻¹ * W S T x)) :=
    ENNReal.measurable_ofReal.comp (pr_cont S T).measurable
  have hpl : Integrable (fun w => pr S T w * Real.log (rr S T w)) := by
    have := hlogint
    rw [blockLaw_eq S T hT, integrable_withDensity_iff_integrable_smul' hdensm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at this
    refine this.congr (Filter.Eventually.of_forall fun w => ?_)
    simp only [smul_eq_mul]
    rw [show (S.card : ℝ)⁻¹ * W S T w = pr S T w from rfl, ENNReal.toReal_ofReal (pr_pos S hS T hT w).le]; rfl
  have hRHS : ∫ w, Real.log (rr S T w) ∂(blockLaw S T) = ∫ w, pr S T w * Real.log (rr S T w) := by
    rw [blockLaw_eq S T hT, integral_withDensity_eq_integral_toReal_smul hdensm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1; funext w; simp only [smul_eq_mul]
    rw [show (S.card : ℝ)⁻¹ * W S T w = pr S T w from rfl, ENNReal.toReal_ofReal (pr_pos S hS T hT w).le]
  have hFcont : Continuous F := by
    simp only [hF_def]
    refine ((pr_cont S T).comp continuous_snd).mul
      ((gd_cont _).comp (continuous_fst.sub continuous_snd)) |>.mul ?_
    exact (rr_cont S T hT).comp continuous_snd |>.log (fun p => (rr_pos S hS T hT p.2).ne')
  have hsecw : ∀ w, ∫ x, F (x, w) = pr S T w * Real.log (rr S T w) := by
    intro w
    have : (fun x => F (x, w)) = fun x => (pr S T w * Real.log (rr S T w)) *
        gaussianDensity m (Real.sqrt h) (x - w) := by funext x; simp only [hF_def]; ring
    rw [this, integral_const_mul, gd_integral_one _ hsh, mul_one]
  have hFint : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hFcont.aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall fun w => ?_
      have : (fun x => F (x, w)) = fun x => (pr S T w * Real.log (rr S T w)) *
          gaussianDensity m (Real.sqrt h) (x - w) := by funext x; simp only [hF_def]; ring
      rw [this]; exact (gd_integrable _ hsh w).const_mul _
    · have : (fun w => ∫ x, ‖F (x, w)‖) = fun w => ‖pr S T w * Real.log (rr S T w)‖ := by
        funext w
        have : (fun x => ‖F (x, w)‖) = fun x => ‖pr S T w * Real.log (rr S T w)‖ *
            gaussianDensity m (Real.sqrt h) (x - w) := by
          funext x; simp only [hF_def]
          rw [show pr S T w * gaussianDensity m (Real.sqrt h) (x - w) * Real.log (rr S T w) =
            (pr S T w * Real.log (rr S T w)) * gaussianDensity m (Real.sqrt h) (x - w) by ring,
            norm_mul, Real.norm_of_nonneg (gd_pos _ hsh _).le]
        rw [this, integral_const_mul, gd_integral_one _ hsh, mul_one]
      rw [this]; exact hpl.norm
  set K : E m → ℝ := fun x => ∫ w, F (x, w) with hK
  have hKint : Integrable K := hFint.integral_prod_left
  have hKtot : ∫ x, K x = ∫ w, pr S T w * Real.log (rr S T w) := by
    have := integral_integral_swap (f := fun x w => F (x, w)) hFint
    simp only [hK]; rw [this]; congr 1; funext w; exact hsecw w
  have hsec : ∀ᵐ x, Integrable (fun w => F (x, w)) := hFint.prod_right_ae
  -- pointwise estimate for a.e. x
  have hpt : ∀ᵐ x, pr S τ x * (‖D x‖ ^ 2 / (2 * v)) ≤
      K x + pr Finset.univ τ x - pr S τ x := by
    filter_upwards [hsec] with x hx
    have hj : ∀ (S' : Finset (Cube m)) (w : E m), pr S' T w * gaussianDensity m (Real.sqrt h) (x - w) =
        (S'.card : ℝ)⁻¹ * ∑ y ∈ S', gaussianDensity m τ (x - vertex y) *
          gaussianDensity m s (w - (a • vertex y + κ • x)) := fun S' w => jS_eq S' T h τ hT hh hτ hτp x w
    have hGc : Continuous (G x) := by
      simp only [hG]; exact (continuous_const.inner continuous_id).sub continuous_const
    -- I1
    have e1 : (fun w => pr S T w * gaussianDensity m (Real.sqrt h) (x - w) * G x w) =
        fun w => (S.card : ℝ)⁻¹ * ∑ y ∈ S, gaussianDensity m τ (x - vertex y) *
          gaussianDensity m s (w - (a • vertex y + κ • x)) * G x w := by
      funext w; rw [hj, mul_assoc, Finset.sum_mul]
    obtain ⟨i1, I1⟩ := mix_integral S (S.card : ℝ)⁻¹ τ s hs x (fun y => a • vertex y + κ • x) (G x) hGc
      (fun y _ => (std_affine _ (u x) s (Λ x)).1)
    rw [← e1] at i1 I1
    have I1' : ∫ w, pr S T w * gaussianDensity m (Real.sqrt h) (x - w) * G x w =
        pr S τ x * (⟪u x, a • M S τ x + κ • x⟫ - Λ x) := by
      rw [I1, ← S_side S hS τ a κ (Λ x) hτp (u x) x]
      congr 1; apply Finset.sum_congr rfl; intro y _
      rw [(std_affine _ (u x) s (Λ x)).2]
    -- I0
    have e0 : (fun w => pr Finset.univ T w * gaussianDensity m (Real.sqrt h) (x - w) * Real.exp (G x w)) =
        fun w => ((Finset.univ : Finset (Cube m)).card : ℝ)⁻¹ * ∑ y, gaussianDensity m τ (x - vertex y) *
          gaussianDensity m s (w - (a • vertex y + κ • x)) * Real.exp (G x w) := by
      funext w; rw [hj, mul_assoc, Finset.sum_mul]
    obtain ⟨i0, I0⟩ := mix_integral Finset.univ ((Finset.univ : Finset (Cube m)).card : ℝ)⁻¹ τ s hs x
      (fun y => a • vertex y + κ • x) (fun w => Real.exp (G x w)) (Real.continuous_exp.comp hGc)
      (fun y _ => (std_affine_exp _ (u x) s (Λ x)).1)
    rw [← e0] at i0 I0
    have I0' : ∫ w, pr Finset.univ T w * gaussianDensity m (Real.sqrt h) (x - w) * Real.exp (G x w) =
        pr Finset.univ τ x := by
      rw [I0]; unfold pr; congr 1
      have hZ := Z0_pos τ a κ hτp (u x) x
      have hW := W_pos (Finset.univ : Finset (Cube m)) Finset.univ_nonempty τ hτp x
      have : ∀ y : Cube m, gaussianDensity m τ (x - vertex y) *
          ∫ z, Real.exp (G x ((a • vertex y + κ • x) + s • z)) ∂(stdGaussian (E m)) =
          W Finset.univ τ x * ((gaussianDensity m τ (x - vertex y) / W Finset.univ τ x) *
            Real.exp ⟪u x, a • vertex y + κ • x⟫) / Z0 τ a κ (u x) x := by
        intro y
        rw [show (fun z => Real.exp (G x ((a • vertex y + κ • x) + s • z))) =
          fun z => Real.exp (⟪u x, (a • vertex y + κ • x) + s • z⟫ - Λ x) from rfl,
          (std_affine_exp _ (u x) s (Λ x)).2]
        simp only [hΛ]
        rw [show ⟪u x, a • vertex y + κ • x⟫ - (Real.log (Z0 τ a κ (u x) x) + s ^ 2 * ‖u x‖ ^ 2 / 2) +
            s ^ 2 * ‖u x‖ ^ 2 / 2 = ⟪u x, a • vertex y + κ • x⟫ - Real.log (Z0 τ a κ (u x) x) by ring,
          Real.exp_sub, Real.exp_log hZ]
        field_simp
      simp_rw [this]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      change W Finset.univ τ x * Z0 τ a κ (u x) x / Z0 τ a κ (u x) x = W Finset.univ τ x
      field_simp
    -- I2
    have e2 : (fun w => pr S T w * gaussianDensity m (Real.sqrt h) (x - w)) =
        fun w => (S.card : ℝ)⁻¹ * ∑ y ∈ S, gaussianDensity m τ (x - vertex y) *
          gaussianDensity m s (w - (a • vertex y + κ • x)) * (fun _ => (1:ℝ)) w := by
      funext w; rw [hj]; simp
    obtain ⟨i2, I2⟩ := mix_integral S (S.card : ℝ)⁻¹ τ s hs x (fun y => a • vertex y + κ • x)
      (fun _ => (1:ℝ)) continuous_const (fun y _ => integrable_const _)
    rw [← e2] at i2 I2
    have I2' : ∫ w, pr S T w * gaussianDensity m (Real.sqrt h) (x - w) = pr S τ x := by
      rw [I2]; unfold pr W; simp
    -- pointwise inequality in w
    have hpw : ∀ w, pr S T w * gaussianDensity m (Real.sqrt h) (x - w) * G x w - F (x, w) ≤
        pr Finset.univ T w * gaussianDensity m (Real.sqrt h) (x - w) * Real.exp (G x w) -
          pr S T w * gaussianDensity m (Real.sqrt h) (x - w) := by
      intro w
      have hρ := rr_pos S hS T hT w
      have hA : 0 ≤ pr Finset.univ T w * gaussianDensity m (Real.sqrt h) (x - w) :=
        mul_nonneg (pr_pos _ Finset.univ_nonempty T hT w).le (gd_pos _ hsh _).le
      have hprS : pr S T w = rr S T w * pr Finset.univ T w := by
        rw [rr_eq S T hT]; field_simp [(pr_pos _ Finset.univ_nonempty T hT w).ne']
      have hl := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (G x w)) hρ)
      rw [Real.log_div (Real.exp_pos _).ne' hρ.ne', Real.log_exp] at hl
      have hl2 : rr S T w * (G x w - Real.log (rr S T w)) ≤ Real.exp (G x w) - rr S T w := by
        have := mul_le_mul_of_nonneg_left hl hρ.le
        have e : rr S T w * (Real.exp (G x w) / rr S T w - 1) = Real.exp (G x w) - rr S T w := by
          field_simp
        linarith [this, e]
      simp only [hF_def]
      rw [hprS]
      nlinarith [mul_le_mul_of_nonneg_left hl2 hA]
    have hmono : ∫ w, (pr S T w * gaussianDensity m (Real.sqrt h) (x - w) * G x w - F (x, w)) ≤
        ∫ w, (pr Finset.univ T w * gaussianDensity m (Real.sqrt h) (x - w) * Real.exp (G x w) -
          pr S T w * gaussianDensity m (Real.sqrt h) (x - w)) := integral_mono (i1.sub hx) (i0.sub i2) hpw
    rw [integral_sub i1 hx, integral_sub i0 i2, I1', I0', I2'] at hmono
    -- Hoeffding
    have hL := log_Z0_le τ a κ s hτp ha (u x) x
    have hkey : ‖D x‖ ^ 2 / (2 * v) ≤ ⟪u x, a • M S τ x + κ • x⟫ - Λ x := by
      have h1 : ⟪u x, a • M S τ x + κ • x⟫ - ⟪u x, a • M Finset.univ τ x + κ • x⟫ = v⁻¹ * ‖D x‖ ^ 2 := by
        rw [← inner_sub_right]
        have : a • M S τ x + κ • x - (a • M Finset.univ τ x + κ • x) = D x := by
          simp only [hD, smul_sub]; abel
        rw [this]; simp only [hu]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      have h2 : ‖u x‖ ^ 2 = v⁻¹ ^ 2 * ‖D x‖ ^ 2 := by
        simp only [hu]; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      simp only [hΛ] at hL ⊢
      rw [← hv_def] at hL
      have : ‖D x‖ ^ 2 / (2 * v) = v⁻¹ * ‖D x‖ ^ 2 - v * (v⁻¹ ^ 2 * ‖D x‖ ^ 2) / 2 := by
        field_simp; ring
      rw [this, ← h2]; linarith
    have hpS := (pr_pos S hS τ hτp x).le
    calc pr S τ x * (‖D x‖ ^ 2 / (2 * v)) ≤ pr S τ x * (⟪u x, a • M S τ x + κ • x⟫ - Λ x) :=
          mul_le_mul_of_nonneg_left hkey hpS
      _ ≤ K x + pr Finset.univ τ x - pr S τ x := by simp only [hK]; linarith
  -- integrate
  have hLint : Integrable (fun x => pr S τ x * (‖D x‖ ^ 2 / (2 * v))) := by
    have hDc : Continuous D := by
      simp only [hD]
      exact ((M_cont S hS τ hτp).sub (M_cont _ Finset.univ_nonempty τ hτp)).const_smul a
    refine Integrable.mono' ((pr_integrable S τ hτp).mul_const ((2 * a * Real.sqrt m) ^ 2 / (2 * v)))
      ((pr_cont S τ).mul ((hDc.norm.pow 2).div_const _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have hpS := (pr_pos S hS τ hτp x).le
    have hDb : ‖D x‖ ≤ 2 * a * Real.sqrt m := by
      simp only [hD]
      rw [norm_smul, Real.norm_of_nonneg ha]
      calc a * ‖M S τ x - M Finset.univ τ x‖ ≤ a * (‖M S τ x‖ + ‖M Finset.univ τ x‖) := by
            gcongr; exact norm_sub_le _ _
        _ ≤ a * (Real.sqrt m + Real.sqrt m) := by
            gcongr
            · exact norm_M_le S hS τ hτp x
            · exact norm_M_le _ Finset.univ_nonempty τ hτp x
        _ = _ := by ring
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
  calc ∫ x, pr S τ x * (‖D x‖ ^ 2 / (2 * v))
      ≤ ∫ x, (K x + pr Finset.univ τ x - pr S τ x) :=
        integral_mono_ae hLint ((hKint.add (pr_integrable _ τ hτp)).sub (pr_integrable S τ hτp)) hpt
    _ = ∫ x, K x := by
        rw [integral_sub (f := fun x => K x + pr Finset.univ τ x) (g := pr S τ)
            (hKint.add (pr_integrable _ τ hτp)) (pr_integrable S τ hτp),
          integral_add (f := K) (g := pr Finset.univ τ) hKint (pr_integrable _ τ hτp), pr_integral _ Finset.univ_nonempty τ hτp,
          pr_integral S hS τ hτp]; ring
    _ = _ := by rw [hKtot, hRHS]

theorem pre (S : Finset (Cube m)) (hS : S.Nonempty) (T h τ : ℝ) (hT : 0 < T) (hh : 0 < h)
    (hτ : τ ^ 2 = T ^ 2 + h) (hτp : 0 < τ) :
    fisherError S τ ≤ ENNReal.ofReal (2 * ((T * Real.sqrt h / τ) ^ 2 + (h / τ ^ 2) ^ 2 * m) / h ^ 2 *
        ∫ w, Real.log (rr S T w) ∂(blockLaw S T)) ∧
      0 ≤ ∫ w, Real.log (rr S T w) ∂(blockLaw S T) := by
  set v := (T * Real.sqrt h / τ) ^ 2 + (h / τ ^ 2) ^ 2 * m with hv_def
  have hv : 0 < v := by positivity
  set a := h / τ ^ 2 with ha_def
  have ha : 0 ≤ a := by positivity
  set D : E m → E m := fun x => a • (M S τ x - M Finset.univ τ x) with hD
  set g : E m → ℝ := fun x => pr S τ x * (‖D x‖ ^ 2 / (2 * v)) with hg
  have hcore : ∫ x, g x ≤ ∫ w, Real.log (rr S T w) ∂(blockLaw S T) := core S hS T h τ hT hh hτ hτp
  have hgnn : ∀ x, 0 ≤ g x := fun x => mul_nonneg (pr_pos S hS τ hτp x).le (by positivity)
  have hgint : Integrable g := by
    have hDc : Continuous D := by
      simp only [hD]
      exact ((M_cont S hS τ hτp).sub (M_cont _ Finset.univ_nonempty τ hτp)).const_smul a
    refine Integrable.mono' ((pr_integrable S τ hτp).mul_const ((2 * a * Real.sqrt m) ^ 2 / (2 * v)))
      ((pr_cont S τ).mul ((hDc.norm.pow 2).div_const _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    have hpS := (pr_pos S hS τ hτp x).le
    have hDb : ‖D x‖ ≤ 2 * a * Real.sqrt m := by
      simp only [hD]
      rw [norm_smul, Real.norm_of_nonneg ha]
      calc a * ‖M S τ x - M Finset.univ τ x‖ ≤ a * (‖M S τ x‖ + ‖M Finset.univ τ x‖) := by
            gcongr; exact norm_sub_le _ _
        _ ≤ a * (Real.sqrt m + Real.sqrt m) := by
            gcongr
            · exact norm_M_le S hS τ hτp x
            · exact norm_M_le _ Finset.univ_nonempty τ hτp x
        _ = _ := by ring
    rw [Real.norm_of_nonneg (hgnn x)]
    simp only [hg]
    gcongr
  have hL0 : 0 ≤ ∫ w, Real.log (rr S T w) ∂(blockLaw S T) :=
    le_trans (integral_nonneg hgnn) hcore
  refine ⟨?_, hL0⟩
  set C := 2 * v / h ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  -- pointwise identity
  have hpt : ∀ x, ENNReal.ofReal ((S.card : ℝ)⁻¹ * W S τ x) *
      ENNReal.ofReal (‖blockScore S τ x - nullScore m τ x‖ ^ 2) = ENNReal.ofReal (C * g x) := by
    intro x
    show ENNReal.ofReal (pr S τ x) * _ = _
    rw [← ENNReal.ofReal_mul (pr_pos S hS τ hτp x).le]
    congr 1
    rw [blockScore_eq S hS τ hτp x, nullScore_eq τ hτp x, ← smul_sub,
      sub_sub_sub_cancel_right]
    simp only [hg, hD, hC, ha_def]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)]
    show (S.card : ℝ)⁻¹ * W S τ x * _ = 2 * v / h ^ 2 * ((S.card : ℝ)⁻¹ * W S τ x * _)
    field_simp
  have hc1 : Continuous (fun x => ‖blockScore S τ x - nullScore m τ x‖) := by
    have : (fun x => blockScore S τ x - nullScore m τ x) =
        fun x => (τ ^ 2)⁻¹ • (M S τ x - x) - (τ ^ 2)⁻¹ • (M Finset.univ τ x - x) := by
      funext x; rw [blockScore_eq S hS τ hτp x, nullScore_eq τ hτp x]
    have h1 : Continuous (fun x => blockScore S τ x - nullScore m τ x) := by
      rw [this]
      have c1 := M_cont S hS τ hτp
      have c2 := M_cont (Finset.univ : Finset (Cube m)) Finset.univ_nonempty τ hτp
      fun_prop
    exact h1.norm
  have hm1 : Measurable (fun x => ENNReal.ofReal ((S.card : ℝ)⁻¹ * W S τ x)) :=
    ENNReal.measurable_ofReal.comp (pr_cont S τ).measurable
  have hm2 : Measurable (fun x => ENNReal.ofReal (‖blockScore S τ x - nullScore m τ x‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hc1.pow 2).measurable
  unfold fisherError squaredError
  rw [blockLaw_eq S τ hτp, lintegral_withDensity_eq_lintegral_mul _ hm1 hm2]
  simp only [Pi.mul_apply, hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal (hgint.const_mul C)
      (Filter.Eventually.of_forall fun x => mul_nonneg hC0 (hgnn x)), integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcore hC0)

end F6

open ParallelDiffusionLB.NearIsotropic in
theorem solution (m : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (hm : 2 ≤ m) (hmg : Real.sqrt 2 * γ ≤ m)
    (S : Finset (Cube m)) (hS : S.Nonempty) (τ : ℝ) (hτ : γ ≤ τ) :
    fisherError S τ ≤ ENNReal.ofReal (2 * Real.exp 1 * (m : ℝ) ^ 2 / (γ ^ 2 * τ ^ 2)) *
      InformationTheory.klDiv (blockLaw S (nearbyNoise m γ τ)) (nullLaw m (nearbyNoise m γ τ)) := by
  have hτp : 0 < τ := lt_of_lt_of_le hγ hτ
  have hmpos : (0 : ℝ) < m := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h2 : 2 * γ ^ 2 ≤ (m : ℝ) ^ 2 := by
    have h0 : 0 ≤ Real.sqrt 2 * γ := by positivity
    have := mul_self_le_mul_self h0 hmg
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  set lam := 1 - γ ^ 2 / (m : ℝ) ^ 2 with hlam
  have hq : γ ^ 2 / (m : ℝ) ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hlam0 : 0 < lam := by
    have : 0 < γ ^ 2 / (m : ℝ) ^ 2 := by positivity
    linarith
  set T := nearbyNoise m γ τ with hTdef
  have hT : 0 < T := by
    simp only [hTdef, nearbyNoise]; exact mul_pos hτp (Real.sqrt_pos.2 hlam0)
  have hT2 : T ^ 2 = τ ^ 2 * lam := by
    simp only [hTdef, nearbyNoise]; rw [mul_pow, Real.sq_sqrt hlam0.le]
  set h := τ ^ 2 * (γ ^ 2 / (m : ℝ) ^ 2) with hhdef
  have hh : 0 < h := by positivity
  have hτ2 : τ ^ 2 = T ^ 2 + h := by rw [hT2, hhdef, hlam]; ring
  obtain ⟨hpre, hL0⟩ := F6.pre S hS T h τ hT hh hτ2 hτp
  have hkl := (infra_klDiv_blockLaw S hS T hT).2
  rw [hkl]
  refine le_trans hpre ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hrr : (∫ w, Real.log (F6.rr S T w) ∂(blockLaw S T)) =
      ∫ x, Real.log ((S.card : ℝ)⁻¹ * ∑ y ∈ S, likelihood T y x) ∂(blockLaw S T) := rfl
  rw [← hrr]
  apply mul_le_mul_of_nonneg_right _ hL0
  -- constant comparison
  have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh.le
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hkey : 2 * ((T * Real.sqrt h / τ) ^ 2 + (h / τ ^ 2) ^ 2 * m) / h ^ 2 =
      2 * lam * (m : ℝ) ^ 2 / (γ ^ 2 * τ ^ 2) + 2 * m / τ ^ 4 := by
    rw [div_pow, mul_pow, hsq, hT2, hhdef]
    field_simp
  rw [hkey]
  have hγ2 : γ ^ 2 ≤ τ ^ 2 := by nlinarith
  have hA : 2 * (m : ℝ) / τ ^ 4 ≤ 2 * m / (γ ^ 2 * τ ^ 2) := by
    rw [show τ ^ 4 = τ ^ 2 * τ ^ 2 by ring]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [sq_nonneg τ]
  have hB : 2 * lam * (m : ℝ) ^ 2 / (γ ^ 2 * τ ^ 2) + 2 * m / (γ ^ 2 * τ ^ 2) ≤
      2 * Real.exp 1 * (m : ℝ) ^ 2 / (γ ^ 2 * τ ^ 2) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hlam1 : lam ≤ 1 := by
      have : 0 ≤ γ ^ 2 / (m : ℝ) ^ 2 := by positivity
      linarith
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith
  linarith
