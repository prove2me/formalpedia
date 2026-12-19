-- Prove2me | solution 1 for UniformKIV.gaussian_norm_upper_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:18:07.945654+00:00
-- url     : https://prove2.me/submissions/1c4ab314-69ad-441d-8c8e-a8953f9994bb

import Mathlib
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Theorems.hex_42.hex_2b.Thm_HighDimStat_TailBounds_lipschitz_gaussian_concentration

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

namespace UniformKIV.Borell

lemma one_add_sq_half_le_cosh (r : ℝ) : 1 + r ^ 2 / 2 ≤ Real.cosh r := by
  have h := sum_le_hasSum (Finset.range 2) (fun i _ => by
      rw [pow_mul]; exact div_nonneg (pow_nonneg (sq_nonneg r) _) (by positivity))
    (Real.hasSum_cosh r)
  simpa [Finset.sum_range_succ] using h

lemma sq_le_exp_add_exp (r : ℝ) : r ^ 2 ≤ Real.exp r + Real.exp (-r) := by
  have h := one_add_sq_half_le_cosh r
  rw [Real.cosh_eq] at h
  linarith [Real.exp_pos r, Real.exp_pos (-r)]

section SG

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Lower Chernoff bound for a sub-Gaussian variable. -/
lemma sg_lower_unused {Z : Ω → ℝ} {σ : ℝ} (hZ : HighDimStat.TailBounds.IsSubGaussian Z P σ)
    (hσ : 0 < σ) (t : ℝ) (ht : 0 ≤ t) :
    P.real {ω | Z ω - ∫ ω', Z ω' ∂P ≤ -t} ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  obtain ⟨-, hint, hmgf⟩ := hZ
  set m := ∫ ω', Z ω' ∂P
  set l := t / σ ^ 2 with hl
  have hl0 : 0 ≤ l := by positivity
  have hset : {ω | Z ω - m ≤ -t} ⊆
      {ω | Real.exp (l * t) ≤ Real.exp ((-l) * (Z ω - m))} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    exact Real.exp_le_exp.2 (by nlinarith)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => (Real.exp_pos ((-l) * (Z ω - m))).le) (hint (-l))
    (Real.exp (l * t))
  have h1 : P.real {ω | Z ω - m ≤ -t} ≤
      P.real {ω | Real.exp (l * t) ≤ Real.exp ((-l) * (Z ω - m))} := measureReal_mono hset
  have h2 := hmgf (-l)
  have hexp : Real.exp (l * t) * P.real {ω | Z ω - m ≤ -t} ≤
      Real.exp (σ ^ 2 * (-l) ^ 2 / 2) :=
    ((mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans hmark).trans h2
  have h3 : P.real {ω | Z ω - m ≤ -t} ≤
      Real.exp (σ ^ 2 * (-l) ^ 2 / 2) / Real.exp (l * t) := by
    rw [le_div_iff₀ (Real.exp_pos _)]; linarith [mul_comm (Real.exp (l * t)) (P.real {ω | Z ω - m ≤ -t})]
  rw [← Real.exp_sub] at h3
  refine h3.trans (le_of_eq ?_)
  congr 1
  rw [hl]; field_simp; ring

/-- Variance bound for a sub-Gaussian variable. -/
lemma sg_var {Z : Ω → ℝ} {σ : ℝ} (hZ : HighDimStat.TailBounds.IsSubGaussian Z P σ) :
    Integrable (fun ω => (Z ω - ∫ ω', Z ω' ∂P) ^ 2) P ∧
    ∫ ω, (Z ω - ∫ ω', Z ω' ∂P) ^ 2 ∂P ≤ σ ^ 2 := by
  obtain ⟨hZi, hint, hmgf⟩ := hZ
  set m := ∫ ω', Z ω' ∂P
  have hX2 : Integrable (fun ω => (Z ω - m) ^ 2) P := by
    refine ((hint 1).add (hint (-1))).mono' ((hZi.sub (integrable_const m)).aestronglyMeasurable.pow 2) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := sq_le_exp_add_exp (Z ω - m)
    simpa using this
  refine ⟨hX2, ?_⟩
  have hbound : ∀ l : ℝ, 0 < l →
      ∫ ω, (Z ω - m) ^ 2 ∂P ≤ σ ^ 2 * Real.exp (σ ^ 2 * l ^ 2 / 2) := by
    intro l hl
    have ia : Integrable (fun ω => Real.exp (l * (Z ω - m))) P := hint l
    have ib : Integrable (fun ω => Real.exp (-l * (Z ω - m))) P := hint (-l)
    have iapb : Integrable (fun ω => Real.exp (l * (Z ω - m)) + Real.exp (-l * (Z ω - m))) P :=
      ia.add ib
    have iapb2 : Integrable (fun ω => (Real.exp (l * (Z ω - m)) + Real.exp (-l * (Z ω - m))) / 2)
        P := iapb.div_const 2
    have iab : Integrable (fun ω => (Real.exp (l * (Z ω - m)) + Real.exp (-l * (Z ω - m))) / 2 - 1)
        P := iapb2.sub (integrable_const 1)
    have hpt : ∀ ω, l ^ 2 / 2 * (Z ω - m) ^ 2 ≤
        (Real.exp (l * (Z ω - m)) + Real.exp (-l * (Z ω - m))) / 2 - 1 := by
      intro ω
      have h := one_add_sq_half_le_cosh (l * (Z ω - m))
      rw [Real.cosh_eq] at h
      have e : -(l * (Z ω - m)) = -l * (Z ω - m) := by ring
      rw [e] at h
      nlinarith
    have hm := integral_mono (hX2.const_mul (l ^ 2 / 2)) iab hpt
    rw [integral_const_mul, integral_sub iapb2 (integrable_const 1),
      integral_div, integral_add ia ib, integral_const] at hm
    simp only [probReal_univ, smul_eq_mul, one_mul] at hm
    have h1 := hmgf l
    have h2 := hmgf (-l)
    rw [neg_sq] at h2
    set u := σ ^ 2 * l ^ 2 / 2 with hu
    have hu0 : 0 ≤ u := by positivity
    -- e^u - 1 ≤ u e^u
    have heu : Real.exp u - 1 ≤ u * Real.exp u := by
      have := Real.add_one_le_exp (-u)
      have h3 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos u]
    have hle : l ^ 2 / 2 * ∫ ω, (Z ω - m) ^ 2 ∂P ≤ l ^ 2 / 2 * (σ ^ 2 * Real.exp u) := by
      have : u * Real.exp u = l ^ 2 / 2 * (σ ^ 2 * Real.exp u) := by rw [hu]; ring
      linarith
    exact le_of_mul_le_mul_left hle (by positivity)
  have ht : Filter.Tendsto (fun l : ℝ => σ ^ 2 * Real.exp (σ ^ 2 * l ^ 2 / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (σ ^ 2)) := by
    have hc : Continuous (fun l : ℝ => σ ^ 2 * Real.exp (σ ^ 2 * l ^ 2 / 2)) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun l hl => hbound l hl)


/-- Upper Chernoff bound for a sub-Gaussian variable. -/
lemma sg_upper {Z : Ω → ℝ} {σ : ℝ} (hZ : HighDimStat.TailBounds.IsSubGaussian Z P σ)
    (hσ : 0 < σ) (t : ℝ) (ht : 0 ≤ t) :
    P.real {ω | t ≤ Z ω - ∫ ω', Z ω' ∂P} ≤ Real.exp (-t ^ 2 / (2 * σ ^ 2)) := by
  obtain ⟨-, hint, hmgf⟩ := hZ
  set m := ∫ ω', Z ω' ∂P
  set l := t / σ ^ 2 with hl
  have hl0 : 0 ≤ l := by positivity
  have hset : {ω | t ≤ Z ω - m} ⊆
      {ω | Real.exp (l * t) ≤ Real.exp (l * (Z ω - m))} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    exact Real.exp_le_exp.2 (by nlinarith)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => (Real.exp_pos (l * (Z ω - m))).le) (hint l)
    (Real.exp (l * t))
  have h1 : P.real {ω | t ≤ Z ω - m} ≤
      P.real {ω | Real.exp (l * t) ≤ Real.exp (l * (Z ω - m))} := measureReal_mono hset
  have h2 := hmgf l
  have hexp : Real.exp (l * t) * P.real {ω | t ≤ Z ω - m} ≤
      Real.exp (σ ^ 2 * l ^ 2 / 2) :=
    ((mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans hmark).trans h2
  have h3 : P.real {ω | t ≤ Z ω - m} ≤
      Real.exp (σ ^ 2 * l ^ 2 / 2) / Real.exp (l * t) := by
    rw [le_div_iff₀ (Real.exp_pos _)]; linarith [mul_comm (Real.exp (l * t)) (P.real {ω | t ≤ Z ω - m})]
  rw [← Real.exp_sub] at h3
  refine h3.trans (le_of_eq ?_)
  congr 1
  rw [hl]; field_simp; ring

end SG


section FD

open Matrix
open scoped MatrixOrder

variable {k : ℕ}

lemma cov_expand (μ : Measure (EuclideanSpace ℝ (Fin k))) (x y : EuclideanSpace ℝ (Fin k)) :
    covarianceBilin μ x y = ∑ i, ∑ j, x i * y j *
      covarianceBilin μ (EuclideanSpace.basisFun (Fin k) ℝ i)
        (EuclideanSpace.basisFun (Fin k) ℝ j) := by
  set b := EuclideanSpace.basisFun (Fin k) ℝ
  have ex : x = ∑ i, x i • b i := by
    conv_lhs => rw [← b.sum_repr' x]
    simp [b, EuclideanSpace.inner_single_left]
  have ey : y = ∑ j, y j • b j := by
    conv_lhs => rw [← b.sum_repr' y]
    simp [b, EuclideanSpace.inner_single_left]
  conv_lhs => rw [ex, ey]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Finite-dimensional Gaussian norm lower tail. -/

lemma fd_tail_up (μ : Measure (EuclideanSpace ℝ (Fin k))) [IsGaussian μ] (hm : μ[id] = 0)
    {s : ℝ} (hs : 0 < s) (hcov : ∀ x, covarianceBilin μ x x ≤ s ^ 2 * ‖x‖ ^ 2)
    (t : ℝ) (ht : 0 ≤ t) :
    μ.real {y | Real.sqrt (∫ y, ‖y‖ ^ 2 ∂μ) + t < ‖y‖} ≤
      Real.exp (-t ^ 2 / (2 * s ^ 2)) := by
  classical
  set b := EuclideanSpace.basisFun (Fin k) ℝ with hb
  set S : Matrix (Fin k) (Fin k) ℝ := fun i j => covarianceBilin μ (b i) (b j) with hSdef
  have hbil : ∀ x y : EuclideanSpace ℝ (Fin k), covarianceBilin μ x y = x ⬝ᵥ S *ᵥ y := by
    intro x y
    rw [cov_expand μ x y]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, hSdef]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hSpsd : S.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      rw [Matrix.conjTranspose_apply]
      simp only [hSdef, star_trivial]
      exact covarianceBilin_comm _ _
    · have := covarianceBilin_self_nonneg (μ := μ) (WithLp.toLp 2 v)
      rw [hbil] at this
      simpa using this
  set μ' := multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) S with hμ'
  have hμeq : μ = μ' := by
    refine IsGaussian.ext ?_ ?_
    · rw [hm, hμ', integral_id_multivariateGaussian']
    · ext x y
      rw [hμ', covarianceBilin_multivariateGaussian hSpsd, hbil]
  set A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) with hA
  have hμ'A : μ' = (stdGaussian (EuclideanSpace ℝ (Fin k))).map A := by
    rw [hμ', multivariateGaussian]
    congr 1
    funext x
    simp [hA]
  -- operator norm bound
  have hadj : ∀ z, ‖A.adjoint z‖ ≤ s * ‖z‖ := by
    intro z
    have h1 : covarianceBilin μ' z z = ‖A.adjoint z‖ ^ 2 := by
      rw [hμ'A, covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
        innerSL_apply_apply, real_inner_self_eq_norm_sq]
    have h2 := hcov z
    rw [hμeq, h1] at h2
    have h3 : ‖A.adjoint z‖ ^ 2 ≤ (s * ‖z‖) ^ 2 := by rw [mul_pow]; exact h2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h3
  have hAn : ‖A‖ ≤ s := by
    rw [← ContinuousLinearMap.adjoint.norm_map A]
    exact ContinuousLinearMap.opNorm_le_bound _ hs.le hadj
  -- apply Gaussian concentration to f x = ‖A x‖ under the standard Gaussian
  set γ := stdGaussian (EuclideanSpace ℝ (Fin k)) with hγ
  set f : EuclideanSpace ℝ (Fin k) → ℝ := fun x => ‖A x‖ with hf
  have hLip : HighDimStat.TailBounds.IsLLipschitz f s := by
    intro x y
    simp only [hf]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← map_sub]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
  have hX : HasGaussianLaw (id : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)) γ :=
    IsGaussian.hasGaussianLaw_id
  have hmean0 : γ[id] = 0 := integral_id_stdGaussian
  have hmean : ∀ i, ∫ ω, (id ω : EuclideanSpace ℝ (Fin k)) i ∂γ = 0 := by
    intro i
    have e : ∀ ω : EuclideanSpace ℝ (Fin k), (id ω) i = ⟪b i, ω⟫_ℝ := fun ω => by
      simp [hb, EuclideanSpace.inner_single_left]
    simp_rw [e]
    have h1 := integral_inner (𝕜 := ℝ) (IsGaussian.integrable_id (μ := γ)) (b i)
    simp only [id] at h1
    rw [h1]
    have : ∫ ω, ω ∂γ = 0 := integral_id_stdGaussian
    rw [this, inner_zero_right]
  have hcovI : ∀ i j, ∫ ω, (id ω : EuclideanSpace ℝ (Fin k)) i * (id ω) j ∂γ =
      if i = j then 1 else 0 := by
    intro i j
    have h1 := covarianceBilin_apply (μ := γ) IsGaussian.memLp_two_id (b i) (b j)
    rw [covarianceBilin_stdGaussian, innerSL_apply_apply, hmean0] at h1
    have e : ∀ ω : EuclideanSpace ℝ (Fin k), (id ω) i * (id ω) j =
        ⟪b i, ω - 0⟫_ℝ * ⟪b j, ω - 0⟫_ℝ := fun ω => by
      simp [hb, EuclideanSpace.inner_single_left]
    simp_rw [e]
    rw [← h1]
    exact orthonormal_iff_ite.1 b.orthonormal i j
  obtain ⟨hSG, -⟩ := HighDimStat.TailBounds.lipschitz_gaussian_concentration (Prob := γ)
    id f s hX hmean hcovI hLip
  simp only [id] at hSG
  have hZi : Integrable (fun ω => f ω - ∫ ω', f ω' ∂γ) γ := hSG.1
  have hfi : Integrable f γ := by
    have : Integrable (fun ω => (f ω - ∫ ω', f ω' ∂γ) + ∫ ω', f ω' ∂γ) γ :=
      hZi.add (integrable_const (∫ ω', f ω' ∂γ))
    simpa using this
  have hEZ : ∫ ω, (f ω - ∫ ω', f ω' ∂γ) ∂γ = 0 := by
    rw [integral_sub hfi (integrable_const _), integral_const]; simp
  obtain ⟨hV2, hV⟩ := sg_var hSG
  have hlow := sg_upper hSG hs t ht
  rw [hEZ] at hV2 hV hlow
  simp only [sub_zero] at hV2 hV hlow
  set m := ∫ ω', f ω' ∂γ with hmdef
  -- second moment identity
  have hf2 : Integrable (fun ω => f ω ^ 2) γ := by
    have e : (fun ω => f ω ^ 2) = fun ω => (f ω - m) ^ 2 + 2 * m * f ω - m ^ 2 := by
      funext ω; ring
    rw [e]
    exact ((hV2.add (hfi.const_mul (2 * m))).sub (integrable_const _))
  have hM2 : ∫ y, ‖y‖ ^ 2 ∂μ = ∫ ω, f ω ^ 2 ∂γ := by
    rw [hμeq, hμ'A, integral_map A.continuous.aemeasurable (by fun_prop)]
  have hvar : ∫ ω, (f ω - m) ^ 2 ∂γ = ∫ ω, f ω ^ 2 ∂γ - m ^ 2 := by
    have e : (fun ω => (f ω - m) ^ 2) = fun ω => f ω ^ 2 - 2 * m * f ω + m ^ 2 := by
      funext ω; ring
    have i1 : Integrable (fun ω => f ω ^ 2 - 2 * m * f ω) γ := hf2.sub (hfi.const_mul (2 * m))
    rw [e, integral_add i1 (integrable_const _), integral_sub hf2 (hfi.const_mul (2 * m)),
      integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    rw [← hmdef]; ring
  set M2 := ∫ y, ‖y‖ ^ 2 ∂μ with hM2def
  have hM20 : 0 ≤ M2 := integral_nonneg fun y => by positivity
  have hvar0 : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂γ := integral_nonneg fun ω => sq_nonneg _
  have hmsq : m ^ 2 ≤ M2 := by rw [hM2]; linarith
  have hkey : m ≤ Real.sqrt M2 := Real.le_sqrt_of_sq_le hmsq
  have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin k) | Real.sqrt M2 + t < ‖y‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [hμeq, hμ'A, map_measureReal_apply A.continuous.measurable hmeas]
  refine (measureReal_mono ?_).trans hlow
  intro x hx
  simp only [Set.preimage_setOf_eq, Set.mem_setOf_eq] at hx ⊢
  show t ≤ ‖A x‖ - m
  linarith

end FD

section Proj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Coordinates with respect to a finite family: `z ↦ (⟪v i, z⟫)_i`. -/
noncomputable def projE {n : ℕ} (v : Fin n → E) : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i => innerSL ℝ (v i))

lemma projE_apply {n : ℕ} (v : Fin n → E) (z : E) (i : Fin n) : projE v z i = ⟪v i, z⟫_ℝ := by
  simp [projE]

lemma norm_projE_sq {n : ℕ} (v : Fin n → E) (z : E) :
    ‖projE v z‖ ^ 2 = ∑ i, ⟪v i, z⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [projE_apply, Real.norm_eq_abs, sq_abs]

lemma norm_projE_le {n : ℕ} {v : Fin n → E} (hv : Orthonormal ℝ v) (z : E) :
    ‖projE v z‖ ≤ ‖z‖ := by
  have h := hv.sum_inner_products_le (x := z) (s := Finset.univ)
  have h2 : ‖projE v z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_projE_sq]
    refine le_of_eq_of_le ?_ h
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).1 h2

lemma opNorm_projE_le {n : ℕ} {v : Fin n → E} (hv : Orthonormal ℝ v) : ‖projE v‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]; exact norm_projE_le hv z

end Proj

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]

lemma isGaussian_of_cov {ν : Measure E} {C : E →L[ℝ] E} (hν : IsGaussianWithCov ν C) :
    IsGaussian ν := by
  haveI := hν.1
  refine isGaussian_of_map_eq_gaussianReal fun L => ?_
  set h := (InnerProductSpace.toDual ℝ E).symm L
  refine ⟨0, (⟪h, C h⟫_ℝ).toNNReal, ?_⟩
  have e : (⇑L) = fun x => ⟪x, h⟫_ℝ := by
    funext x
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rw [e]
  exact hν.2 h

lemma mean_zero_of_cov {ν : Measure E} {C : E →L[ℝ] E} (hν : IsGaussianWithCov ν C)
    [IsGaussian ν] : ν[id] = 0 := by
  refine ext_inner_left ℝ fun h => ?_
  rw [inner_zero_right]
  have hi : Integrable (id : E → E) ν := IsGaussian.integrable_id
  rw [← integral_inner hi h]
  have hm : Measurable (fun z : E => ⟪z, h⟫_ℝ) := (continuous_id.inner continuous_const).measurable
  have e : ∫ z, ⟪h, id z⟫_ℝ ∂ν = ∫ x, x ∂(ν.map fun z => ⟪z, h⟫_ℝ) := by
    rw [integral_map hm.aemeasurable (by fun_prop)]
    congr 1; funext z; simp [real_inner_comm]
  rw [e, hν.2 h, integral_id_gaussianReal]

lemma cov_self_le {ν : Measure E} {C : E →L[ℝ] E} (hν : IsGaussianWithCov ν C) [IsGaussian ν]
    {s : ℝ} (hC : ∀ h : E, ⟪h, C h⟫_ℝ ≤ s ^ 2 * ‖h‖ ^ 2) (x : E) :
    covarianceBilin ν x x ≤ s ^ 2 * ‖x‖ ^ 2 := by
  rw [covarianceBilin_self IsGaussian.memLp_two_id]
  have hm : Measurable (fun z : E => ⟪z, x⟫_ℝ) := (continuous_id.inner continuous_const).measurable
  have e : (fun u : E => ⟪x, u⟫_ℝ) = (fun u : E => ⟪u, x⟫_ℝ) := by
    funext u; rw [real_inner_comm]
  rw [e, ← variance_id_map hm.aemeasurable, hν.2 x, variance_id_gaussianReal]
  rcases le_or_gt (⟪x, C x⟫_ℝ) 0 with h0 | h0
  · rw [Real.toNNReal_of_nonpos h0]; simp; positivity
  · rw [Real.coe_toNNReal _ h0.le]; exact hC x

/-- Gaussian lower tail for the norm of a finite-dimensional projection. -/
lemma proj_tail_up {ν : Measure E} [IsGaussian ν] (hm : ν[id] = 0) {s : ℝ} (hs : 0 < s)
    (hcov : ∀ x, covarianceBilin ν x x ≤ s ^ 2 * ‖x‖ ^ 2) {n : ℕ} {v : Fin n → E}
    (hv : Orthonormal ℝ v) (t : ℝ) (ht : 0 ≤ t) :
    ν.real {z | Real.sqrt (∫ z, ‖projE v z‖ ^ 2 ∂ν) + t < ‖projE v z‖} ≤
      Real.exp (-t ^ 2 / (2 * s ^ 2)) := by
  set T := projE v with hT
  have hm' : (ν.map T)[id] = 0 := by
    show ∫ x, x ∂(ν.map T) = 0
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id T]
    have : ∫ x, x ∂ν = 0 := hm
    rw [this, map_zero]
  have hcov' : ∀ x, covarianceBilin (ν.map T) x x ≤ s ^ 2 * ‖x‖ ^ 2 := by
    intro x
    rw [covarianceBilin_map IsGaussian.memLp_two_id]
    refine (hcov _).trans ?_
    have h1 : ‖T.adjoint x‖ ≤ ‖x‖ := by
      refine (T.adjoint.le_opNorm x).trans ?_
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact (mul_le_of_le_one_left (norm_nonneg _) (opNorm_projE_le hv))
    have h2 : ‖T.adjoint x‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have h := fd_tail_up (ν.map T) hm' hs hcov' t ht
  have hM : ∫ y, ‖y‖ ^ 2 ∂(ν.map T) = ∫ z, ‖T z‖ ^ 2 ∂ν :=
    integral_map T.continuous.aemeasurable (by fun_prop)
  rw [hM] at h
  have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin n) |
      Real.sqrt (∫ z, ‖T z‖ ^ 2 ∂ν) + t < ‖y‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [map_measureReal_apply T.continuous.measurable hmeas] at h
  exact h

lemma hasSum_sq {ι : Type*} (b : HilbertBasis ι ℝ E) (v : E) :
    HasSum (fun i => ⟪b i, v⟫_ℝ ^ 2) (‖v‖ ^ 2) := by
  have := b.hasSum_inner_mul_inner v v
  rw [real_inner_self_eq_norm_sq] at this
  have e : (fun i => ⟪b i, v⟫_ℝ ^ 2) = fun i => ⟪v, b i⟫_ℝ * ⟪b i, v⟫_ℝ := by
    funext i; rw [real_inner_comm (b i) v, sq]
  rw [e]; exact this

lemma upper_core {ν : Measure E} [IsGaussian ν] (hm : ν[id] = 0) {s : ℝ} (hs : 0 < s)
    (hcov : ∀ x, covarianceBilin ν x x ≤ s ^ 2 * ‖x‖ ^ 2) {τ : ℝ}
    (hτ : ∫ z, ‖z‖ ^ 2 ∂ν ≤ τ) (t : ℝ) (ht : 0 ≤ t) :
    ν {z | Real.sqrt τ + t < ‖z‖} ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * s ^ 2))) := by
  classical
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ E
  haveI : Countable w := by
    have hdisj : Pairwise (fun i j : w =>
        Disjoint (Metric.ball (b i) (1 / 2)) (Metric.ball (b j) (1 / 2))) := by
      intro i j hij
      refine Metric.ball_disjoint_ball ?_
      rw [dist_eq_norm]
      have h1 : ‖b i - b j‖ ^ 2 = 2 := by
        rw [@norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j,
          b.orthonormal.2 hij]; norm_num
      nlinarith [norm_nonneg (b i - b j)]
    exact Pairwise.countable_of_isOpen_disjoint hdisj (fun _ => Metric.isOpen_ball)
      (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  have hint2 : Integrable (fun z : E => ‖z‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 IsGaussian.memLp_two_id
  set r := Real.sqrt τ + t with hr
  have hr0 : 0 ≤ r := by positivity
  set A : Finset w → Set E := fun F => {z | r ^ 2 < ∑ i ∈ F, ⟪b i, z⟫_ℝ ^ 2} with hA
  have hsub : {z | r < ‖z‖} ⊆ ⋃ F, A F := by
    intro z hz
    have hz' : r < ‖z‖ := hz
    have h2 : r ^ 2 < ‖z‖ ^ 2 := by nlinarith
    obtain ⟨F, hF⟩ := ((hasSum_sq b z).eventually (lt_mem_nhds h2)).exists
    exact Set.mem_iUnion.2 ⟨F, hF⟩
  have hdir : Directed (· ⊆ ·) A := by
    intro F G
    refine ⟨F ∪ G, fun z hz => ?_, fun z hz => ?_⟩
    · exact lt_of_lt_of_le (show r ^ 2 < ∑ i ∈ F, ⟪b i, z⟫_ℝ ^ 2 from hz)
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun _ _ _ => sq_nonneg _)
    · exact lt_of_lt_of_le (show r ^ 2 < ∑ i ∈ G, ⟪b i, z⟫_ℝ ^ 2 from hz)
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        fun _ _ _ => sq_nonneg _)
  refine (measure_mono hsub).trans ?_
  rw [hdir.measure_iUnion]
  refine iSup_le fun F => ?_
  set e := F.equivFin
  set v : Fin F.card → E := fun i => b (e.symm i : w) with hv
  have hvo : Orthonormal ℝ v :=
    b.orthonormal.comp _ (Subtype.val_injective.comp e.symm.injective)
  have hreix : ∀ z, ∑ i ∈ F, ⟪b i, z⟫_ℝ ^ 2 = ‖projE v z‖ ^ 2 := by
    intro z
    rw [norm_projE_sq, ← Finset.sum_coe_sort F]
    exact (Equiv.sum_comp e.symm (fun x : F => ⟪b x, z⟫_ℝ ^ 2)).symm
  have hpi : Integrable (fun z => ‖projE v z‖ ^ 2) ν := by
    refine hint2.mono' ((projE v).continuous.comp_aestronglyMeasurable
      aestronglyMeasurable_id |>.norm.pow 2) (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_projE_le hvo z) 2
  have hM : Real.sqrt (∫ z, ‖projE v z‖ ^ 2 ∂ν) ≤ Real.sqrt τ := by
    refine Real.sqrt_le_sqrt (le_trans (integral_mono hpi hint2 fun z => ?_) hτ)
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_projE_le hvo z) 2
  have hAF : A F ⊆ {z | Real.sqrt (∫ z, ‖projE v z‖ ^ 2 ∂ν) + t < ‖projE v z‖} := by
    intro z hz
    have hz' : r ^ 2 < ∑ i ∈ F, ⟪b i, z⟫_ℝ ^ 2 := hz
    rw [hreix] at hz'
    have : r < ‖projE v z‖ := by
      by_contra hc; push_neg at hc; nlinarith [norm_nonneg (projE v z)]
    show Real.sqrt (∫ z, ‖projE v z‖ ^ 2 ∂ν) + t < ‖projE v z‖
    linarith
  have hp := proj_tail_up hm hs hcov hvo t ht
  refine (measure_mono hAF).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
  exact ENNReal.ofReal_le_ofReal hp

end Hilbert

end UniformKIV.Borell

open UniformKIV.Borell in
theorem solution {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) (C : E →L[ℝ] E) (hν : IsGaussianWithCov ν C)
    (s τ : ℝ) (hs : 0 ≤ s) (hC : ∀ h : E, ⟪h, C h⟫_ℝ ≤ s ^ 2 * ‖h‖ ^ 2)
    (hτ : ∫ z, ‖z‖ ^ 2 ∂ν ≤ τ) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    (ν {z : E | Real.sqrt τ + (2 + Real.sqrt (2 * Real.log (1 / η))) * s < ‖z‖}).toReal ≤ η := by
  haveI := hν.1
  haveI : IsGaussian ν := isGaussian_of_cov hν
  have hm := mean_zero_of_cov hν
  set L := Real.log (1 / η) with hL
  have hL0 : 0 < L := Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hη0).2 hη1)
  have core : ∀ s' : ℝ, s < s' →
      ν {z | Real.sqrt τ + Real.sqrt (2 * L) * s' < ‖z‖} ≤ ENNReal.ofReal η := by
    intro s' hs'
    have hs'0 : 0 < s' := lt_of_le_of_lt hs hs'
    have hC' : ∀ h : E, ⟪h, C h⟫_ℝ ≤ s' ^ 2 * ‖h‖ ^ 2 := fun h =>
      (hC h).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hs'.le 2) (by positivity))
    have hcov := cov_self_le hν hC'
    have h := upper_core hm hs'0 hcov hτ (Real.sqrt (2 * L) * s') (by positivity)
    have e : -(Real.sqrt (2 * L) * s') ^ 2 / (2 * s' ^ 2) = -L := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
    have e2 : Real.exp (-L) = η := by
      rw [hL, Real.exp_neg, Real.exp_log (by positivity)]; simp
    rw [e, e2] at h
    exact h
  set S : ℕ → Set E := fun k =>
    {z | Real.sqrt τ + Real.sqrt (2 * L) * (s + 1 / ((k : ℝ) + 1)) < ‖z‖} with hSdef
  have hsub : {z : E | Real.sqrt τ + (2 + Real.sqrt (2 * L)) * s < ‖z‖} ⊆ ⋃ k, S k := by
    intro z hz
    have hz' : Real.sqrt τ + (2 + Real.sqrt (2 * L)) * s < ‖z‖ := hz
    have hgap : 0 < ‖z‖ - Real.sqrt τ - Real.sqrt (2 * L) * s := by nlinarith
    set g := ‖z‖ - Real.sqrt τ - Real.sqrt (2 * L) * s
    have hq : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.2 (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.sqrt (2 * L) / g)
    refine Set.mem_iUnion.2 ⟨k, ?_⟩
    show Real.sqrt τ + Real.sqrt (2 * L) * (s + 1 / ((k : ℝ) + 1)) < ‖z‖
    have hk1 : Real.sqrt (2 * L) / g < (k : ℝ) + 1 := by linarith
    have h3 : Real.sqrt (2 * L) * (1 / ((k : ℝ) + 1)) < g := by
      rw [div_lt_iff₀ hgap] at hk1
      rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
    nlinarith
  have hdir : Directed (· ⊆ ·) S := by
    intro i j
    refine ⟨max i j, fun z hz => ?_, fun z hz => ?_⟩ <;>
    · show Real.sqrt τ + Real.sqrt (2 * L) * (s + 1 / (((max i j : ℕ) : ℝ) + 1)) < ‖z‖
      refine lt_of_le_of_lt ?_ hz
      gcongr
      · exact_mod_cast (by omega : _ ≤ max i j)
  refine ENNReal.toReal_le_of_le_ofReal hη0.le ?_
  refine (measure_mono hsub).trans ?_
  rw [hdir.measure_iUnion]
  refine iSup_le fun k => core _ ?_
  have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  linarith
