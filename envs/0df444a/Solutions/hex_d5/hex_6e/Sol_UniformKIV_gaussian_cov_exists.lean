-- Prove2me | solution 1 for UniformKIV.gaussian_cov_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:34:22.211996+00:00
-- url     : https://prove2.me/submissions/10084974-18c4-45a2-b6ff-ffcf434dcadf

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Theorems.hex_33.hex_58.Thm_MeasureTheory_isProjectiveLimit_projectiveLimit

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV Filter Topology
open scoped Matrix

namespace GCE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]
variable {ι : Type*} [DecidableEq ι]

/-- Covariance matrix of the coordinates `⟪b i, x⟫` under `ρ`, restricted to `I`. -/
noncomputable def covM (ρ : Measure H) (b : HilbertBasis ι ℝ H) (I : Finset ι) : Matrix I I ℝ :=
  Matrix.of fun i j => ∫ x, ⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ ∂ρ

/-- The finite-dimensional Gaussian family. -/
noncomputable def fam (ρ : Measure H) (b : HilbertBasis ι ℝ H) (I : Finset ι) : Measure (I → ℝ) :=
  (multivariateGaussian 0 (covM ρ b I)).map (MeasurableEquiv.toLp 2 (I → ℝ)).symm

lemma abs_inner_mul_le (b : HilbertBasis ι ℝ H) (i j : ι) (x : H) :
    |⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ| ≤ ‖x‖ ^ 2 := by
  rw [abs_mul, sq]
  have h1 : |⟪b i, x⟫_ℝ| ≤ ‖x‖ := by
    have := abs_real_inner_le_norm (b i) x
    rwa [b.orthonormal.1 i, one_mul] at this
  have h2 : |⟪b j, x⟫_ℝ| ≤ ‖x‖ := by
    have := abs_real_inner_le_norm (b j) x
    rwa [b.orthonormal.1 j, one_mul] at this
  exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)

lemma integrable_inner_mul {ρ : Measure H} (hint : Integrable (fun x => ‖x‖ ^ 2) ρ)
    (b : HilbertBasis ι ℝ H) (i j : ι) :
    Integrable (fun x => ⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ) ρ := by
  refine hint.mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact ((innerSL ℝ (b i)).continuous.mul (innerSL ℝ (b j)).continuous).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact abs_inner_mul_le b i j x

lemma quadForm {ρ : Measure H} (hint : Integrable (fun x => ‖x‖ ^ 2) ρ)
    (b : HilbertBasis ι ℝ H) (I : Finset ι) (c : I → ℝ) :
    c ⬝ᵥ covM ρ b I *ᵥ c = ∫ x, (∑ i, c i * ⟪b i, x⟫_ℝ) ^ 2 ∂ρ := by
  have e : (fun x => (∑ i, c i * ⟪b i, x⟫_ℝ) ^ 2) =
      fun x => ∑ i, ∑ j, c i * c j * (⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ) := by
    funext x
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e, integral_finset_sum (s := Finset.univ)
    (f := fun i x => ∑ j, c i * c j * (⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ))
    (fun i _ => integrable_finset_sum _ fun j _ => (integrable_inner_mul hint b i j).const_mul _)]
  simp only [dotProduct, Matrix.mulVec, covM, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum (s := Finset.univ)
    (f := fun j x => c i * c j * (⟪b i, x⟫_ℝ * ⟪b j, x⟫_ℝ))
    (fun j _ => (integrable_inner_mul hint b i j).const_mul _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]; ring

lemma posSemidef_covM {ρ : Measure H} (hint : Integrable (fun x => ‖x‖ ^ 2) ρ)
    (b : HilbertBasis ι ℝ H) (I : Finset ι) : (covM ρ b I).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun c => ?_⟩
  · simp only [covM, Matrix.of_apply, star_trivial]
    congr 1; funext x; ring
  · rw [star_trivial, quadForm hint]
    exact integral_nonneg fun x => sq_nonneg _

lemma covM_submatrix (ρ : Measure H) (b : HilbertBasis ι ℝ H) {I J : Finset ι} (hJI : J ⊆ I) :
    (covM ρ b I).submatrix (fun i : J ↦ ⟨i.1, hJI i.2⟩) (fun i : J ↦ ⟨i.1, hJI i.2⟩) =
    covM ρ b J := rfl

lemma isProjective_fam {ρ : Measure H} (hint : Integrable (fun x => ‖x‖ ^ 2) ρ)
    (b : HilbertBasis ι ℝ H) :
    IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) (fam ρ b) := by
  intro I J hJI
  nth_rw 2 [fam]
  rw [Measure.map_map]
  · have : (Finset.restrict₂ (π := fun _ ↦ ℝ) hJI ∘ (MeasurableEquiv.toLp 2 (I → ℝ)).symm) =
        WithLp.ofLp ∘ (EuclideanSpace.restrict₂ hJI) := by ext; simp
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop),
      (measurePreserving_restrict₂_multivariateGaussian (posSemidef_covM hint b I) hJI).map_eq,
      covM_submatrix]
    rfl
  · exact Finset.measurable_restrict₂ _
  · fun_prop

instance (ρ : Measure H) (b : HilbertBasis ι ℝ H) (I : Finset ι) :
    IsProbabilityMeasure (fam ρ b I) := by
  unfold fam
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma map_inner_mvG {I : Type*} [Fintype I] [DecidableEq I] {S : Matrix I I ℝ}
    (hS : S.PosSemidef) (c : EuclideanSpace ℝ I) :
    (multivariateGaussian 0 S).map (fun z => ⟪c, z⟫_ℝ) =
      gaussianReal 0 (c ⬝ᵥ S *ᵥ c).toNNReal := by
  have := IsGaussian.map_eq_gaussianReal (μ := multivariateGaussian 0 S) (innerSL ℝ c)
  rw [show (fun z => ⟪c, z⟫_ℝ) = ⇑(innerSL ℝ c) from rfl, this,
    ← covarianceBilin_multivariateGaussian hS, covarianceBilin_self IsGaussian.memLp_two_id]
  congr 1
  rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian, map_zero]

/-- Law of a finite linear combination of coordinates under a projective limit. -/
lemma map_sum_eq {ρ : Measure H} (hint : Integrable (fun x => ‖x‖ ^ 2) ρ)
    (b : HilbertBasis ι ℝ H) {μ : Measure (ι → ℝ)}
    (hμ : IsProjectiveLimit μ (fam ρ b)) (F : Finset ι) (c : ι → ℝ) :
    μ.map (fun y => ∑ i ∈ F, c i * y i) =
      gaussianReal 0 (∫ x, (∑ i ∈ F, c i * ⟪b i, x⟫_ℝ) ^ 2 ∂ρ).toNNReal := by
  set g : (F → ℝ) → ℝ := fun u => ∑ i : F, c i * u i with hg
  have e1 : (fun y : ι → ℝ => ∑ i ∈ F, c i * y i) = g ∘ F.restrict := by
    funext y; simp only [hg, Function.comp_apply, Finset.restrict]
    exact (Finset.sum_coe_sort F (fun i => c i * y i)).symm
  have hgm : Measurable g := by fun_prop
  rw [e1, ← Measure.map_map hgm (Finset.measurable_restrict _), hμ F, fam,
    Measure.map_map hgm (by fun_prop)]
  set cF : EuclideanSpace ℝ F := WithLp.toLp 2 (fun i : F => c i)
  have e2 : g ∘ (MeasurableEquiv.toLp 2 (F → ℝ)).symm = fun z => ⟪cF, z⟫_ℝ := by
    funext z
    simp [hg, cF, PiLp.inner_apply, mul_comm]
  rw [e2, map_inner_mvG (posSemidef_covM hint b F)]
  congr 3
  rw [quadForm hint]
  congr 1; funext x
  congr 1
  exact Finset.sum_coe_sort F (fun i => c i * ⟪b i, x⟫_ℝ)

lemma hasSum_sq (b : HilbertBasis ι ℝ H) (v : H) :
    HasSum (fun i => ⟪b i, v⟫_ℝ ^ 2) (‖v‖ ^ 2) := by
  have := b.hasSum_inner_mul_inner v v
  rw [real_inner_self_eq_norm_sq] at this
  have e : (fun i => ⟪b i, v⟫_ℝ ^ 2) = fun i => ⟪v, b i⟫_ℝ * ⟪b i, v⟫_ℝ := by
    funext i; rw [real_inner_comm (b i) v, sq]
  rw [e]; exact this

lemma lintegral_sq_norm [Countable ι] (b : HilbertBasis ι ℝ H) (Q : Measure H) :
    ∫⁻ z, ENNReal.ofReal (‖z‖ ^ 2) ∂Q = ∑' i, ∫⁻ z, ENNReal.ofReal (⟪b i, z⟫_ℝ ^ 2) ∂Q := by
  rw [← lintegral_tsum]
  · congr 1; funext z
    have h := hasSum_sq b z
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h.summable]
  · intro i
    have : AEStronglyMeasurable (fun z : H => ⟪b i, z⟫_ℝ) Q :=
      (innerSL ℝ (b i)).continuous.aestronglyMeasurable
    exact (this.pow 2).aemeasurable.ennreal_ofReal

section Main
variable [Countable ι]

lemma lintegral_sq_coord {ρ : Measure H} (hint : Integrable (fun x => ‖x‖ ^ 2) ρ)
    (b : HilbertBasis ι ℝ H) {μ : Measure (ι → ℝ)} (hμ : IsProjectiveLimit μ (fam ρ b))
    (i : ι) :
    ∫⁻ y, ENNReal.ofReal (y i ^ 2) ∂μ = ∫⁻ x, ENNReal.ofReal (⟪b i, x⟫_ℝ ^ 2) ∂ρ := by
  have hlaw := map_sum_eq hint b hμ {i} (fun _ => 1)
  simp only [Finset.sum_singleton, one_mul] at hlaw
  have hm : Measurable (fun y : ι → ℝ => y i) := measurable_pi_apply i
  rw [← lintegral_map (f := fun s : ℝ => ENNReal.ofReal (s ^ 2)) (by fun_prop) hm, hlaw]
  have hi2 : Integrable (fun x => ⟪b i, x⟫_ℝ ^ 2) ρ := by
    simpa [sq] using integrable_inner_mul hint b i i
  rw [← ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun x => sq_nonneg _)]
  have hg : Integrable (fun s : ℝ => s ^ 2)
      (gaussianReal 0 (∫ x, ⟪b i, x⟫_ℝ ^ 2 ∂ρ).toNNReal) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun s => sq_nonneg _)]
  congr 1
  rw [← variance_of_integral_eq_zero aemeasurable_id' integral_id_gaussianReal,
    variance_fun_id_gaussianReal, Real.coe_toNNReal _ (integral_nonneg fun x => sq_nonneg _)]

lemma ae_summable {ρ : Measure H} (hint : Integrable (fun x => ‖x‖ ^ 2) ρ)
    (b : HilbertBasis ι ℝ H) {μ : Measure (ι → ℝ)} (hμ : IsProjectiveLimit μ (fam ρ b)) :
    ∀ᵐ y ∂μ, Summable fun i => y i ^ 2 := by
  have hmeas : ∀ i, Measurable (fun y : ι → ℝ => ENNReal.ofReal (y i ^ 2)) := fun i => by
    fun_prop
  have hfin : ∫⁻ y, ∑' i, ENNReal.ofReal (y i ^ 2) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (fun i => (hmeas i).aemeasurable)]
    simp_rw [lintegral_sq_coord hint b hμ]
    rw [← lintegral_sq_norm b ρ,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => by positivity)]
    exact ENNReal.ofReal_ne_top
  have := ae_lt_top' (Measurable.ennreal_tsum hmeas).aemeasurable hfin
  filter_upwards [this] with y hy
  have := ENNReal.summable_toReal hy.ne
  simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using this

/-- The random element `∑ y_i b_i`. -/
noncomputable def Zmap (b : HilbertBasis ι ℝ H) (y : ι → ℝ) : H := ∑' i, y i • b i

lemma hasSum_Z (b : HilbertBasis ι ℝ H) {y : ι → ℝ} (hy : Summable fun i => y i ^ 2) :
    HasSum (fun i => y i • b i) (Zmap b y) := by
  have hm : Memℓp y 2 := by
    refine memℓp_gen ?_
    simpa [Real.norm_eq_abs, sq_abs, Real.rpow_two] using hy
  exact (b.hasSum_repr_symm ⟨y, hm⟩).summable.hasSum

lemma tendsto_inner_Z (b : HilbertBasis ι ℝ H) {y : ι → ℝ} (hy : Summable fun i => y i ^ 2)
    (h : H) :
    Tendsto (fun F : Finset ι => ∑ i ∈ F, ⟪b i, h⟫_ℝ * y i) atTop (𝓝 ⟪Zmap b y, h⟫_ℝ) := by
  have := (hasSum_Z b hy).mapL (innerSL ℝ h)
  have e : (fun i => innerSL ℝ h (y i • b i)) = fun i => ⟪b i, h⟫_ℝ * y i := by
    funext i; rw [innerSL_apply_apply, inner_smul_right, real_inner_comm, mul_comm]
  rw [e, innerSL_apply_apply, real_inner_comm] at this
  exact this

lemma aemeasurable_Z (b : HilbertBasis ι ℝ H) {μ : Measure (ι → ℝ)}
    (hs : ∀ᵐ y ∂μ, Summable fun i => y i ^ 2) : AEMeasurable (Zmap b) μ := by
  refine aemeasurable_of_tendsto_metrizable_ae (atTop : Filter (Finset ι))
    (f := fun F y => ∑ i ∈ F, y i • b i) (fun F => ?_) ?_
  · exact (continuous_finset_sum _ fun i _ =>
      (continuous_apply i).smul continuous_const).measurable.aemeasurable
  · filter_upwards [hs] with y hy
    exact hasSum_Z b hy

lemma inner_sum_tendsto {ρ : Measure H} (hint : Integrable (fun x => ‖x‖ ^ 2) ρ)
    (b : HilbertBasis ι ℝ H) (h : H) :
    Tendsto (fun F : Finset ι => ∫ x, (∑ i ∈ F, ⟪b i, h⟫_ℝ * ⟪b i, x⟫_ℝ) ^ 2 ∂ρ) atTop
      (𝓝 (∫ x, ⟪h, x⟫_ℝ ^ 2 ∂ρ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖h‖ ^ 2 * ‖x‖ ^ 2) ?_ ?_
    (hint.const_mul _) ?_
  · exact Eventually.of_forall fun F => Continuous.aestronglyMeasurable
      ((continuous_finset_sum _ fun i _ => continuous_const.mul
        (innerSL ℝ (b i)).continuous).pow 2)
  · refine Eventually.of_forall fun F => Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc _ ≤ (∑ i ∈ F, ⟪b i, h⟫_ℝ ^ 2) * (∑ i ∈ F, ⟪b i, x⟫_ℝ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ ‖h‖ ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul (sum_le_hasSum F (fun _ _ => sq_nonneg _) (hasSum_sq b h))
            (sum_le_hasSum F (fun _ _ => sq_nonneg _) (hasSum_sq b x))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  · refine Eventually.of_forall fun x => ?_
    have := b.hasSum_inner_mul_inner h x
    have e : (fun i => ⟪h, b i⟫_ℝ * ⟪b i, x⟫_ℝ) = fun i => ⟪b i, h⟫_ℝ * ⟪b i, x⟫_ℝ := by
      funext i; rw [real_inner_comm]
    rw [e] at this
    exact ((continuous_pow 2).tendsto _).comp this

lemma map_inner_Z {ρ : Measure H} (hint : Integrable (fun x => ‖x‖ ^ 2) ρ)
    (b : HilbertBasis ι ℝ H) {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
    (hμ : IsProjectiveLimit μ (fam ρ b)) (h : H) :
    μ.map (fun y => ⟪Zmap b y, h⟫_ℝ) = gaussianReal 0 (∫ x, ⟪h, x⟫_ℝ ^ 2 ∂ρ).toNNReal := by
  have hs := ae_summable hint b hμ
  have hZ := aemeasurable_Z b hs
  have hZh : AEMeasurable (fun y => ⟪Zmap b y, h⟫_ℝ) μ :=
    (continuous_id.inner continuous_const).measurable.comp_aemeasurable hZ
  refine Measure.ext_of_charFun (funext fun t => ?_)
  set v : Finset ι → ℝ := fun F => ∫ x, (∑ i ∈ F, ⟪b i, h⟫_ℝ * ⟪b i, x⟫_ℝ) ^ 2 ∂ρ with hvdef
  set V := ∫ x, ⟪h, x⟫_ℝ ^ 2 ∂ρ with hVdef
  have hv0 : ∀ F, 0 ≤ v F := fun F => integral_nonneg fun x => sq_nonneg _
  have hV0 : 0 ≤ V := integral_nonneg fun x => sq_nonneg _
  set S : Finset ι → (ι → ℝ) → ℝ := fun F y => ∑ i ∈ F, ⟪b i, h⟫_ℝ * y i with hSdef
  have hSc : ∀ F, Continuous (S F) := fun F =>
    continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i)
  have h1 : ∀ F : Finset ι, ∫ y, Complex.exp ((t : ℂ) * (S F y : ℂ) * Complex.I) ∂μ =
      Complex.exp (-(v F : ℂ) * (t : ℂ) ^ 2 / 2) := by
    intro F
    have := congrArg (fun m => charFun m t) (map_sum_eq hint b hμ F (fun i => ⟪b i, h⟫_ℝ))
    rw [charFun_gaussianReal, charFun_apply_real,
      integral_map (hSc F).measurable.aemeasurable (by fun_prop)] at this
    rw [this, Real.coe_toNNReal _ (hv0 F)]
    congr 1; push_cast; ring
  have hlim1 : Tendsto (fun F : Finset ι =>
      ∫ y, Complex.exp ((t : ℂ) * (S F y : ℂ) * Complex.I) ∂μ) atTop
      (𝓝 (∫ y, Complex.exp ((t : ℂ) * (⟪Zmap b y, h⟫_ℝ : ℂ) * Complex.I) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun F => Continuous.aestronglyMeasurable (by fun_prop)
    · refine Eventually.of_forall fun F => Eventually.of_forall fun y => ?_
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hs] with y hy
      have := tendsto_inner_Z b hy h
      have hg : Continuous (fun s : ℝ => Complex.exp ((t : ℂ) * (s : ℂ) * Complex.I)) := by
        fun_prop
      exact (hg.tendsto _).comp this
  have hlim2 : Tendsto (fun F => Complex.exp (-(v F : ℂ) * (t : ℂ) ^ 2 / 2)) atTop
      (𝓝 (Complex.exp (-(V : ℂ) * (t : ℂ) ^ 2 / 2))) := by
    have hg : Continuous (fun s : ℝ => Complex.exp (-(s : ℂ) * (t : ℂ) ^ 2 / 2)) := by
      fun_prop
    exact (hg.tendsto V).comp (inner_sum_tendsto hint b h)
  have key := tendsto_nhds_unique (hlim1.congr h1) hlim2
  rw [charFun_apply_real, integral_map hZh (by fun_prop), charFun_gaussianReal,
    Real.coe_toNNReal _ hV0, key]
  congr 1; push_cast; ring

end Main

end GCE

namespace GCE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma norm_outer_le (x y : E) : ‖outer x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold outer
  rw [ContinuousLinearMap.norm_smulRight_apply]; simp [mul_comm]

lemma continuous_outer : Continuous (fun p : E × E => outer p.1 p.2) := by
  unfold outer; fun_prop

lemma quad {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → E)
    (hf : AEStronglyMeasurable f P) (hf2 : Integrable (fun ω => ‖f ω‖ ^ 2) P) (h : E) :
    ⟪h, (∫ ω, outer (f ω) (f ω) ∂P) h⟫_ℝ = ∫ ω, ⟪h, f ω⟫_ℝ ^ 2 ∂P := by
  have hint : Integrable (fun ω => outer (f ω) (f ω)) P := by
    have hm : AEStronglyMeasurable (fun ω => outer (f ω) (f ω)) P :=
      continuous_outer.comp_aestronglyMeasurable (hf.prodMk hf)
    refine hf2.mono' hm (Filter.Eventually.of_forall fun ω => ?_)
    exact (norm_outer_le _ _).trans (by rw [sq])
  rw [ContinuousLinearMap.integral_apply hint]
  have hi : Integrable (fun ω => outer (f ω) (f ω) h) P :=
    (ContinuousLinearMap.apply ℝ E h).integrable_comp hint
  rw [← integral_inner hi]
  congr 1; funext ω
  simp only [outer, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [inner_smul_right, real_inner_comm h (f ω), sq]

end GCE

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    (ρ : Measure H) [IsProbabilityMeasure ρ] (a : ℝ) (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) :
    ∃ ν : Measure H, IsGaussianWithCov ν (∫ x, outer x x ∂ρ) := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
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
  have hint : Integrable (fun x : H => ‖x‖ ^ 2) ρ := by
    refine Integrable.of_bound (continuous_norm.pow 2).aestronglyMeasurable (a ^ 2) ?_
    filter_upwards [ha] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hP := GCE.isProjective_fam hint b
  set μ := projectiveLimit (α := fun _ : w => ℝ) (GCE.fam ρ b) hP
  have hμ : IsProjectiveLimit μ (GCE.fam ρ b) := isProjectiveLimit_projectiveLimit hP
  haveI : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hZ := GCE.aemeasurable_Z b (GCE.ae_summable hint b hμ)
  refine ⟨μ.map (GCE.Zmap b), Measure.isProbabilityMeasure_map hZ, fun h => ?_⟩
  have hcm : Measurable (fun x : H => ⟪x, h⟫_ℝ) := (continuous_id.inner continuous_const).measurable
  have hq := GCE.quad ρ (fun x => x) aestronglyMeasurable_id hint h
  rw [AEMeasurable.map_map_of_aemeasurable hcm.aemeasurable hZ, hq]
  exact GCE.map_inner_Z hint b hμ h
