-- Prove2me | solution 1 for ZORiem.RGD.proposition_2_1_b
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:31:14.982571+00:00
-- url     : https://prove2.me/submissions/4bc93655-8279-49ca-9a4b-cf7c88964ba3

import Mathlib
import Definitions.hex_7c.hex_56.Def_ProjLikeRetr_Retractor_IsSubmanifold
import Definitions.hex_e8.hex_4e.Def_ZORiem_RGD_IsRetraction
import Definitions.hex_6b.hex_5d.Def_ZORiem_RGD_rgrad
import Definitions.hex_78.hex_ac.Def_ZORiem_RGD_zoGrad

open MeasureTheory ProbabilityTheory ProjLikeRetr.Retractor
open scoped InnerProductSpace
open Filter Topology
open scoped RealInnerProductSpace

theorem tc_coord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ℓ : F →L[ℝ] ℝ)
    (S : Set F) (z : F) (hz : ℓ z = 0) (hS : ∀ s ∈ S, ℓ s = 0) :
    ∀ y ∈ tangentConeAt ℝ S z, ℓ y = 0 := by
  intro y hy
  obtain ⟨α, l, hl, c, d, hd, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hy
  have h1 : Tendsto (fun n => ℓ (c n • d n)) l (𝓝 (ℓ y)) := (ℓ.continuous.tendsto y).comp hcd
  have h2 : ∀ᶠ n in l, ℓ (c n • d n) = 0 := by
    filter_upwards [hds] with n hn
    have := hS _ hn
    rw [map_add, hz, zero_add] at this
    rw [map_smul, this, smul_zero]
  have h3 : Tendsto (fun n => ℓ (c n • d n)) l (𝓝 0) :=
    tendsto_const_nhds.congr' (h2.mono fun n hn => hn.symm)
  exact tendsto_nhds_unique h1 h3

theorem tangent_finrank_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (d : ℕ) (hM : IsSubmanifold 1 d M) (x : E) (hx : x ∈ M) :
    Module.finrank ℝ (tangentSpace M x) ≤ d := by
  obtain ⟨hd, hxM, φ, hxs, hφ, hφ', hM'⟩ := hM x hx
  have hdiff : DifferentiableAt ℝ φ x :=
    ((hφ.differentiableOn (by norm_num)) x hxs).differentiableAt (φ.open_source.mem_nhds hxs)
  set L := fderiv ℝ φ x with hL
  have hφx : φ x ∈ φ.target := φ.map_source hxs
  have hdiff' : DifferentiableAt ℝ φ.symm (φ x) :=
    ((hφ'.differentiableOn (by norm_num)) (φ x) hφx).differentiableAt (φ.open_target.mem_nhds hφx)
  have hcomp : HasFDerivAt (φ.symm ∘ φ) ((fderiv ℝ φ.symm (φ x)).comp L) x :=
    HasFDerivAt.comp x hdiff'.hasFDerivAt hdiff.hasFDerivAt
  have hid : HasFDerivAt (φ.symm ∘ φ) (ContinuousLinearMap.id ℝ E) x := by
    refine (hasFDerivAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hxs] with y hy
    simp [φ.left_inv hy]
  have hLinj : ∀ v, fderiv ℝ φ.symm (φ x) (L v) = v := by
    intro v
    have := hcomp.unique hid
    exact congrArg (fun A => A v) this
  -- tangent vectors have vanishing last coordinates
  have hcone : ∀ y ∈ tangentConeAt ℝ M x, ∀ i : Fin (Module.finrank ℝ E), d ≤ i.val →
      (L y) i = 0 := by
    intro y hy i hi
    have hy' : y ∈ tangentConeAt ℝ (M ∩ φ.source) x := by
      rw [tangentConeAt_inter_nhds (φ.open_source.mem_nhds hxs)]; exact hy
    have hf : HasFDerivWithinAt φ L (M ∩ φ.source) x := hdiff.hasFDerivAt.hasFDerivWithinAt
    have hm := hf.mapsTo_tangent_cone hy'
    refine tc_coord (EuclideanSpace.proj i) (φ '' (M ∩ φ.source)) (φ x) ?_ ?_ _ hm
    · have : x ∈ M ∩ φ.source ∧ _ := ⟨⟨hxM, hxs⟩, trivial⟩
      have h2 := (hM' ▸ (show x ∈ M ∩ φ.source from ⟨hxM, hxs⟩))
      exact h2.2 i hi
    · rintro _ ⟨s, hs, rfl⟩
      have h2 := (hM' ▸ hs)
      exact h2.2 i hi
  have hT : ∀ v ∈ tangentSpace M x, ∀ i : Fin (Module.finrank ℝ E), d ≤ i.val → (L v) i = 0 := by
    intro v hv i hi
    unfold tangentSpace at hv
    induction hv using Submodule.span_induction with
    | mem y hy => exact hcone y hy i hi
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul a b _ hb => simp [hb]
  let Λ : tangentSpace M x →ₗ[ℝ] (Fin d → ℝ) :=
    LinearMap.pi fun j : Fin d =>
      ((EuclideanSpace.proj (⟨j.val, lt_of_lt_of_le j.isLt hd⟩ : Fin (Module.finrank ℝ E))).toLinearMap
        ∘ₗ L.toLinearMap) ∘ₗ (tangentSpace M x).subtype
  have hinj : Function.Injective Λ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : L (v : E) = 0 := by
      ext i
      by_cases hi : i.val < d
      · have := congrFun hv ⟨i.val, hi⟩
        simpa [Λ] using this
      · simpa using hT v v.2 i (not_lt.mp hi)
    have := hLinj (v : E)
    rw [h0, map_zero] at this
    exact Subtype.ext this.symm
  simpa using LinearMap.finrank_le_finrank_of_injective hinj


namespace ZMom

lemma dos_hasDeriv (p p' : ℝ → ℝ) (h : ∀ t, HasDerivAt p (p' t) t) :
    deriv (fun t => p t * Real.exp (t ^ 2 / 2))
      = fun t => (p' t + p t * t) * Real.exp (t ^ 2 / 2) := by
  funext t
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t :=
    ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)
  have h3 : HasDerivAt (fun t => p t * Real.exp (t ^ 2 / 2)) _ t := (h t).mul h2.exp
  rw [h3.deriv]
  ring

lemma dos_mgf :
    mgf (fun x : ℝ => x) (gaussianReal 0 1) = fun t => 1 * Real.exp (t ^ 2 / 2) := by
  rw [mgf_fun_id_gaussianReal]
  funext t
  simp

lemma dos_d1 : deriv (fun t : ℝ => 1 * Real.exp (t ^ 2 / 2))
    = fun t => t * Real.exp (t ^ 2 / 2) := by
  have := dos_hasDeriv (fun _ => 1) (fun _ => 0) (fun t => hasDerivAt_const t 1)
  rw [this]
  funext t
  ring

lemma dos_d2 : deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2))
    = fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
  have := dos_hasDeriv (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id t)
  rw [this]
  funext t
  ring

lemma dos_d3 : deriv (fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2))
    = fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
  have := dos_hasDeriv (fun t => 1 + t ^ 2) (fun t => 2 * t)
    (fun t => ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by norm_num))
  rw [this]
  funext t
  ring

lemma dos_d4 : deriv (fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2))
    = fun t => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
  have := dos_hasDeriv (fun t => 3 * t + t ^ 3) (fun t => 3 + 3 * t ^ 2)
    (fun t => (((hasDerivAt_id t).const_mul 3).add (hasDerivAt_pow 3 t)).congr_deriv
      (by norm_num))
  rw [this]
  funext t
  ring

lemma dos_d5 : deriv (fun t : ℝ => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2))
    = fun t => (15 * t + 10 * t ^ 3 + t ^ 5) * Real.exp (t ^ 2 / 2) := by
  have := dos_hasDeriv (fun t => 3 + 6 * t ^ 2 + t ^ 4) (fun t => 12 * t + 4 * t ^ 3)
    (fun t => ((((hasDerivAt_pow 2 t).const_mul 6).const_add 3).add (hasDerivAt_pow 4 t)).congr_deriv
      (by norm_num; ring))
  rw [this]
  funext t
  ring

lemma dos_d6 : deriv (fun t : ℝ => (15 * t + 10 * t ^ 3 + t ^ 5) * Real.exp (t ^ 2 / 2))
    = fun t => (15 + 45 * t ^ 2 + 15 * t ^ 4 + t ^ 6) * Real.exp (t ^ 2 / 2) := by
  have := dos_hasDeriv (fun t => 15 * t + 10 * t ^ 3 + t ^ 5) (fun t => 15 + 30 * t ^ 2 + 5 * t ^ 4)
    (fun t => ((((hasDerivAt_id t).const_mul 15).add ((hasDerivAt_pow 3 t).const_mul 10)).add
      (hasDerivAt_pow 5 t)).congr_deriv (by norm_num; ring))
  rw [this]
  funext t
  ring

lemma dos_m2 : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) 2
  rw [dos_mgf, iteratedDeriv_succ', dos_d1, iteratedDeriv_one, dos_d2] at h
  simp at h
  rw [← h]

lemma dos_m4 : ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) 4
  rw [dos_mgf, iteratedDeriv_succ', dos_d1, iteratedDeriv_succ', dos_d2,
    iteratedDeriv_succ', dos_d3, iteratedDeriv_one, dos_d4] at h
  simp at h
  rw [← h]

lemma dos_m6 : ∫ x, x ^ 6 ∂(gaussianReal 0 1) = 15 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) 6
  rw [dos_mgf, iteratedDeriv_succ', dos_d1, iteratedDeriv_succ', dos_d2,
    iteratedDeriv_succ', dos_d3, iteratedDeriv_succ', dos_d4, iteratedDeriv_succ', dos_d5,
    iteratedDeriv_one, dos_d6] at h
  simp at h
  rw [← h]

lemma dos_int_pow (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x) (by simp) k


section gen
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

lemma gm_int_norm_pow (k : ℕ) (hk : k ≠ 0) :
    Integrable (fun v : F => ‖v‖ ^ k) (stdGaussian F) := by
  have := (IsGaussian.memLp_id (stdGaussian F) (k : ENNReal) (by simp)).integrable_norm_pow hk
  simpa using this

lemma gm_cov (g y : F) : ∫ z, ⟪g, z⟫ * ⟪y, z⟫ ∂(stdGaussian F) = ⟪g, y⟫ := by
  have hμ : MemLp id 2 (stdGaussian F) := IsGaussian.memLp_two_id
  have h := covarianceBilin_apply hμ g y
  rw [covarianceBilin_stdGaussian] at h
  have h0 : ∫ z, id z ∂(stdGaussian F) = 0 := integral_id_stdGaussian
  simp only [h0, sub_zero] at h
  rw [← h]
  exact innerSL_apply_apply ℝ g y

lemma gm_main6 {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ F) (i0 : ι) :
    ∫ u, ⟪b i0, u⟫ ^ 2 * ‖u‖ ^ 4 ∂(stdGaussian F)
      = ((Fintype.card ι : ℝ) + 2) * ((Fintype.card ι : ℝ) + 4) := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, integral_map (Measurable.aemeasurable (by fun_prop))
    (by fun_prop : Continuous fun u : F => ⟪b i0, u⟫ ^ 2 * ‖u‖ ^ 4).aestronglyMeasurable]
  let e : ι → ι → ι → ℕ := fun j k i =>
    ((if i = i0 then 2 else 0) + (if i = j then 2 else 0)) + (if i = k then 2 else 0)
  have key : ∀ x : ι → ℝ, ⟪b i0, ∑ i, x i • b i⟫ ^ 2 * ‖∑ i, x i • b i‖ ^ 4
      = ∑ j, ∑ k, ∏ i, x i ^ (e j k i) := by
    intro x
    have hn : ‖∑ i, x i • b i‖ ^ 2 = ∑ j, x j ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [sq]
    have h4 : ‖∑ i, x i • b i‖ ^ 4 = (∑ j, x j ^ 2) * (∑ k, x k ^ 2) := by
      rw [← hn]; ring
    rw [b.orthonormal.inner_right_fintype, h4, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [e, pow_add, Finset.prod_mul_distrib, pow_ite, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, if_true]
    ring
  simp_rw [key]
  have hint : ∀ j k, Integrable (fun x : ι → ℝ => ∏ i, x i ^ (e j k i))
      (Measure.pi fun _ => gaussianReal 0 1) :=
    fun j k => Integrable.fintype_prod (fun i => dos_int_pow _)
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hint j k))]
  simp_rw [integral_finsetSum _ (fun k _ => hint _ k)]
  have hprod : ∀ j k, ∫ x : ι → ℝ, ∏ i, x i ^ (e j k i) ∂(Measure.pi fun _ => gaussianReal 0 1)
      = ∏ i, ∫ t, t ^ (e j k i) ∂(gaussianReal 0 1) :=
    fun j k => integral_fintype_prod_eq_prod (fun i (t : ℝ) => t ^ (e j k i))
  simp_rw [hprod]
  have hval : ∀ j k, ∏ i, ∫ t, t ^ (e j k i) ∂(gaussianReal 0 1)
      = 1 + 2 * (if j = i0 then 1 else 0) + 2 * (if k = i0 then 1 else 0)
        + 2 * (if j = k then 1 else 0) + 8 * (if j = i0 ∧ k = i0 then 1 else 0) := by
    intro j k
    by_cases hj : j = i0 <;> by_cases hk : k = i0
    · rw [hj, hk]
      rw [Finset.prod_eq_single i0]
      · simp [e, dos_m6]; norm_num
      · intro i _ hi
        simp [e, hi]
      · simp
    · rw [hj]
      rw [Finset.prod_eq_mul i0 k (Ne.symm hk)]
      · simp [e, dos_m4, dos_m2, hk, Ne.symm hk]; norm_num
      · intro i _ hi
        simp [e, hi.1, hi.2]
      · simp
      · simp
    · rw [hk]
      rw [Finset.prod_eq_mul i0 j (Ne.symm hj)]
      · simp [e, dos_m4, dos_m2, hj, Ne.symm hj]; norm_num
      · intro i _ hi
        simp [e, hi.1, hi.2]
      · simp
      · simp
    · by_cases hjk : j = k
      · rw [hjk]
        rw [Finset.prod_eq_mul i0 k (Ne.symm hk)]
        · simp [e, dos_m4, dos_m2, hk, hjk, Ne.symm hk]; norm_num
        · intro i _ hi
          simp [e, hi.1, hi.2]
        · simp
        · simp
      · rw [Finset.prod_eq_one]
        · simp [hj, hk, hjk]
        · intro i _
          by_cases h1 : i = i0 <;> by_cases h2 : i = j <;> by_cases h3 : i = k <;>
            simp_all [e, dos_m2]
  simp_rw [hval]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and]
  ring


lemma gm_main4 {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ F) (i0 : ι) :
    ∫ u, ⟪b i0, u⟫ ^ 2 * ‖u‖ ^ 2 ∂(stdGaussian F) = (Fintype.card ι : ℝ) + 2 := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, integral_map (Measurable.aemeasurable (by fun_prop))
    (by fun_prop : Continuous fun u : F => ⟪b i0, u⟫ ^ 2 * ‖u‖ ^ 2).aestronglyMeasurable]
  let e : ι → ι → ℕ := fun j i => (if i = i0 then 2 else 0) + (if i = j then 2 else 0)
  have key : ∀ x : ι → ℝ, ⟪b i0, ∑ i, x i • b i⟫ ^ 2 * ‖∑ i, x i • b i‖ ^ 2
      = ∑ j, ∏ i, x i ^ (e j i) := by
    intro x
    rw [b.orthonormal.inner_right_fintype, ← real_inner_self_eq_norm_sq,
      b.orthonormal.inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [e, pow_add, Finset.prod_mul_distrib, pow_ite, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, if_true, conj_trivial]
    ring
  simp_rw [key]
  rw [integral_finsetSum _ (fun j _ => Integrable.fintype_prod (fun i => dos_int_pow _))]
  have hprod : ∀ j, ∫ x : ι → ℝ, ∏ i, x i ^ (e j i) ∂(Measure.pi fun _ => gaussianReal 0 1)
      = ∏ i, ∫ t, t ^ (e j i) ∂(gaussianReal 0 1) :=
    fun j => integral_fintype_prod_eq_prod (fun i (t : ℝ) => t ^ (e j i))
  simp_rw [hprod]
  have hval : ∀ j, ∏ i, ∫ t, t ^ (e j i) ∂(gaussianReal 0 1)
      = 1 + (if j = i0 then 2 else 0) := by
    intro j
    by_cases hj : j = i0
    · subst hj
      rw [Finset.prod_eq_single j]
      · simp [e, dos_m4]; norm_num
      · intro i _ hi
        simp [e, hi]
      · simp
    · rw [Finset.prod_eq_one]
      · simp [hj]
      · intro i _
        by_cases h1 : i = i0 <;> by_cases h2 : i = j <;> simp_all [e, dos_m2]
  simp_rw [hval]
  rw [Finset.sum_add_distrib]
  simp

lemma gm_int_inner_sq (g : F) (k : ℕ) :
    Integrable (fun u : F => ⟪g, u⟫ ^ 2 * ‖u‖ ^ k) (stdGaussian F) := by
  refine ((gm_int_norm_pow (F := F) (k + 2) (by omega)).const_mul (‖g‖ ^ 2)).mono'
    (by fun_prop : Continuous fun u : F => ⟪g, u⟫ ^ 2 * ‖u‖ ^ k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  have h1 : |⟪g, u⟫| ≤ ‖g‖ * ‖u‖ := abs_real_inner_le_norm g u
  have h2 : ⟪g, u⟫ ^ 2 ≤ (‖g‖ * ‖u‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ⟪g, u⟫ ^ 2 * ‖u‖ ^ k ≤ (‖g‖ * ‖u‖) ^ 2 * ‖u‖ ^ k :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ‖g‖ ^ 2 * ‖u‖ ^ (k + 2) := by ring

lemma gm_m1 : ∫ u : F, ‖u‖ ^ 2 ∂(stdGaussian F) = (Module.finrank ℝ F : ℝ) := by
  set b := stdOrthonormalBasis ℝ F
  have h1 : ∀ u : F, ‖u‖ ^ 2 = ∑ i, ⟪b i, u⟫ ^ 2 := by
    intro u; rw [b.sum_sq_inner_right]
  simp_rw [h1]
  have hi : ∀ i, Integrable (fun u : F => ⟪b i, u⟫ ^ 2) (stdGaussian F) := by
    intro i; simpa using gm_int_inner_sq (F := F) (b i) 0
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have : ∀ i, ∫ u : F, ⟪b i, u⟫ ^ 2 ∂(stdGaussian F) = 1 := by
    intro i
    have := gm_cov (F := F) (b i) (b i)
    simp only [← sq] at this
    rw [this]; simp
  simp [this]

lemma gm_m2 : ∫ u : F, ‖u‖ ^ 4 ∂(stdGaussian F)
    = (Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) + 2) := by
  set b := stdOrthonormalBasis ℝ F
  have h1 : ∀ u : F, ‖u‖ ^ 4 = ∑ i, ⟪b i, u⟫ ^ 2 * ‖u‖ ^ 2 := by
    intro u; rw [← Finset.sum_mul, b.sum_sq_inner_right]; ring
  simp_rw [h1]
  rw [integral_finsetSum _ (fun i _ => gm_int_inner_sq (b i) 2)]
  simp [gm_main4 b]
  ring

lemma gm_m3 : ∫ u : F, ‖u‖ ^ 6 ∂(stdGaussian F)
    = (Module.finrank ℝ F : ℝ) * (((Module.finrank ℝ F : ℝ) + 2) * ((Module.finrank ℝ F : ℝ) + 4)) := by
  set b := stdOrthonormalBasis ℝ F
  have h1 : ∀ u : F, ‖u‖ ^ 6 = ∑ i, ⟪b i, u⟫ ^ 2 * ‖u‖ ^ 4 := by
    intro u; rw [← Finset.sum_mul, b.sum_sq_inner_right]; ring
  simp_rw [h1]
  rw [integral_finsetSum _ (fun i _ => gm_int_inner_sq (b i) 4)]
  simp [gm_main6 b]

lemma gm_mg (g : F) :
    ∫ u, ⟪g, u⟫ ^ 2 * ‖u‖ ^ 2 ∂(stdGaussian F)
      ≤ ((Module.finrank ℝ F : ℝ) + 4) * ‖g‖ ^ 2 := by
  classical
  by_cases hg0 : g = 0
  · simp [hg0]
  set e : F := ‖g‖⁻¹ • g with he_def
  have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg0
  have hge : g = ‖g‖ • e := by
    rw [he_def, smul_smul, mul_inv_cancel₀ hgn, one_smul]
  have hen : ‖e‖ = 1 := by
    rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgn]
  have hon : Orthonormal ℝ ((↑) : ({e} : Set F) → F) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp [hen]
  obtain ⟨u, b, hsub, hb⟩ := hon.exists_orthonormalBasis_extension
  let i0 : u := ⟨e, hsub (Set.mem_singleton e)⟩
  have hbi0 : b i0 = e := by rw [hb]
  have hcard : (Fintype.card u : ℝ) = Module.finrank ℝ F := by
    rw [Module.finrank_eq_card_basis b.toBasis]
  have h1 : ∀ v : F, ⟪g, v⟫ ^ 2 * ‖v‖ ^ 2 = ‖g‖ ^ 2 * (⟪b i0, v⟫ ^ 2 * ‖v‖ ^ 2) := by
    intro v
    rw [hbi0]
    conv_lhs => rw [hge, real_inner_smul_left]
    ring
  simp_rw [h1]
  rw [integral_const_mul, gm_main4 b i0, hcard]
  nlinarith [sq_nonneg ‖g‖]

lemma gm_mean (g : F) : ∫ u, ⟪g, u⟫ • u ∂(stdGaussian F) = g := by
  have hint : Integrable (fun u : F => ⟪g, u⟫ • u) (stdGaussian F) := by
    refine ((gm_int_norm_pow (F := F) 2 (by norm_num)).const_mul ‖g‖).mono'
      (by fun_prop : Continuous fun u : F => ⟪g, u⟫ • u).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪g, u⟫| * ‖u‖ ≤ (‖g‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm g u) (norm_nonneg _)
      _ = ‖g‖ * ‖u‖ ^ 2 := by ring
  refine ext_inner_left ℝ fun y => ?_
  rw [← integral_inner hint y]
  simp_rw [inner_smul_right]
  exact (gm_cov (F := F) g y).trans (real_inner_comm _ _)


lemma gm_abstract (g : F) (a : ℝ) (ha : 0 ≤ a) (ε : F → ℝ) (hε : Continuous ε)
    (hεb : ∀ v, |ε v| ≤ a * ‖v‖ ^ 2) (d : ℝ) (hd : (Module.finrank ℝ F : ℝ) ≤ d) :
    Integrable (fun v : F => (⟪g, v⟫ + ε v) • v) (stdGaussian F) ∧
    ‖∫ v, (⟪g, v⟫ + ε v) • v ∂(stdGaussian F) - g‖ ≤ a * (d + 3) ^ ((3 : ℝ) / 2) ∧
    ∫⁻ v, ENNReal.ofReal (‖(⟪g, v⟫ + ε v) • v‖ ^ 2) ∂(stdGaussian F)
      ≤ ENNReal.ofReal (2 * a ^ 2 * (d + 6) ^ 3 + 2 * (d + 4) * ‖g‖ ^ 2) := by
  set γ := stdGaussian F with hγ
  set n : ℝ := (Module.finrank ℝ F : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hd0 : 0 ≤ d := hn0.trans hd
  -- integrability of the pieces
  have hmean_int : Integrable (fun u : F => ⟪g, u⟫ • u) γ := by
    refine ((gm_int_norm_pow (F := F) 2 (by norm_num)).const_mul ‖g‖).mono'
      (by fun_prop : Continuous fun u : F => ⟪g, u⟫ • u).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪g, u⟫| * ‖u‖ ≤ (‖g‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm g u) (norm_nonneg _)
      _ = ‖g‖ * ‖u‖ ^ 2 := by ring
  have hcub : Integrable (fun v : F => ‖v‖ ^ 3) γ := gm_int_norm_pow 3 (by norm_num)
  have herr_int : Integrable (fun v : F => ε v • v) γ := by
    refine (hcub.const_mul a).mono'
      (by fun_prop : Continuous fun u : F => ε u • u).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |ε u| * ‖u‖ ≤ (a * ‖u‖ ^ 2) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (hεb u) (norm_nonneg _)
      _ = a * ‖u‖ ^ 3 := by ring
  have hsplit : ∀ v : F, (⟪g, v⟫ + ε v) • v = ⟪g, v⟫ • v + ε v • v := fun v => add_smul _ _ _
  have hGint : Integrable (fun v : F => (⟪g, v⟫ + ε v) • v) γ := by
    simp_rw [hsplit]; exact hmean_int.add herr_int
  refine ⟨hGint, ?_, ?_⟩
  · -- bias
    have h1 : ∫ v, (⟪g, v⟫ + ε v) • v ∂γ = g + ∫ v, ε v • v ∂γ := by
      simp_rw [hsplit]
      rw [integral_add hmean_int herr_int, gm_mean]
    rw [h1, add_sub_cancel_left]
    have hq0 : 0 < Real.sqrt (d + 3) := Real.sqrt_pos.mpr (by linarith)
    set q := Real.sqrt (d + 3) with hq
    have hqq : q ^ 2 = d + 3 := Real.sq_sqrt (by linarith)
    have hpt : ∀ v : F, ‖v‖ ^ 3 ≤ (1 / 2) * (‖v‖ ^ 4 * q⁻¹ + q * ‖v‖ ^ 2) := by
      intro v
      have h : 0 ≤ ‖v‖ ^ 2 * (‖v‖ - q) ^ 2 := by positivity
      have : ‖v‖ ^ 3 * (2 * q) ≤ ‖v‖ ^ 4 + q ^ 2 * ‖v‖ ^ 2 := by nlinarith
      have h2 : ‖v‖ ^ 3 ≤ (‖v‖ ^ 4 + q ^ 2 * ‖v‖ ^ 2) / (2 * q) := by
        rw [le_div_iff₀ (by positivity)]; exact this
      calc ‖v‖ ^ 3 ≤ (‖v‖ ^ 4 + q ^ 2 * ‖v‖ ^ 2) / (2 * q) := h2
        _ = (1 / 2) * (‖v‖ ^ 4 * q⁻¹ + q * ‖v‖ ^ 2) := by field_simp
    have h4 : Integrable (fun v : F => ‖v‖ ^ 4) γ := gm_int_norm_pow 4 (by norm_num)
    have h2 : Integrable (fun v : F => ‖v‖ ^ 2) γ := gm_int_norm_pow 2 (by norm_num)
    have hI3 : ∫ v, ‖v‖ ^ 3 ∂γ ≤ (1 / 2) * (n * (n + 2) * q⁻¹ + q * n) := by
      calc ∫ v, ‖v‖ ^ 3 ∂γ ≤ ∫ v, (1 / 2) * (‖v‖ ^ 4 * q⁻¹ + q * ‖v‖ ^ 2) ∂γ :=
            integral_mono hcub (((h4.mul_const q⁻¹).add (h2.const_mul q)).const_mul _) hpt
        _ = (1 / 2) * (n * (n + 2) * q⁻¹ + q * n) := by
            rw [integral_const_mul, integral_add (h4.mul_const _) (h2.const_mul _),
              integral_mul_const, integral_const_mul, gm_m2, gm_m1]
    calc ‖∫ v, ε v • v ∂γ‖ ≤ ∫ v, ‖ε v • v‖ ∂γ := norm_integral_le_integral_norm _
      _ ≤ ∫ v, a * ‖v‖ ^ 3 ∂γ := by
          refine integral_mono herr_int.norm (hcub.const_mul a) fun v => ?_
          rw [norm_smul, Real.norm_eq_abs]
          calc |ε v| * ‖v‖ ≤ (a * ‖v‖ ^ 2) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (hεb v) (norm_nonneg _)
            _ = a * ‖v‖ ^ 3 := by ring
      _ = a * ∫ v, ‖v‖ ^ 3 ∂γ := integral_const_mul _ _
      _ ≤ a * ((1 / 2) * (n * (n + 2) * q⁻¹ + q * n)) := mul_le_mul_of_nonneg_left hI3 ha
      _ ≤ a * q ^ 3 := by
          refine mul_le_mul_of_nonneg_left ?_ ha
          have hqi : q⁻¹ = q / q ^ 2 := by field_simp
          have hnd : n * (n + 2) ≤ d * (d + 2) := by nlinarith
          have : (1 / 2) * (n * (n + 2) * q⁻¹ + q * n) ≤ (1 / 2) * (d * (d + 2) * q⁻¹ + q * d) := by
            have hqi0 : 0 ≤ q⁻¹ := inv_nonneg.mpr hq0.le
            have := mul_le_mul_of_nonneg_right hnd hqi0
            nlinarith [mul_le_mul_of_nonneg_left hd hq0.le]
          refine this.trans ?_
          have hq3 : q ^ 3 = q * (d + 3) := by rw [pow_succ, hqq]; ring
          have : d * (d + 2) * q⁻¹ = d * (d + 2) * q / (d + 3) := by
            rw [← hqq]; field_simp
          rw [this, hq3]
          have h5 : d * (d + 2) * q / (d + 3) ≤ q * (d + 2) := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg hq0.le hd0, hq0]
          nlinarith [hq0, mul_nonneg hq0.le hd0]
      _ = a * (d + 3) ^ ((3 : ℝ) / 2) := by
          congr 1
          rw [hq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num
  · have h6 : Integrable (fun v : F => ‖v‖ ^ 6) γ := gm_int_norm_pow 6 (by norm_num)
    have hB : Integrable (fun v : F => 2 * (⟪g, v⟫ ^ 2 * ‖v‖ ^ 2) + 2 * a ^ 2 * ‖v‖ ^ 6) γ :=
      ((gm_int_inner_sq g 2).const_mul 2).add (h6.const_mul _)
    have hpt : ∀ v : F, ‖(⟪g, v⟫ + ε v) • v‖ ^ 2 ≤
        2 * (⟪g, v⟫ ^ 2 * ‖v‖ ^ 2) + 2 * a ^ 2 * ‖v‖ ^ 6 := by
      intro v
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h1 : ε v ^ 2 ≤ a ^ 2 * ‖v‖ ^ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hεb v) 2
        rw [sq_abs] at this
        calc ε v ^ 2 ≤ (a * ‖v‖ ^ 2) ^ 2 := this
          _ = a ^ 2 * ‖v‖ ^ 4 := by ring
      have h2 : (⟪g, v⟫ + ε v) ^ 2 ≤ 2 * ⟪g, v⟫ ^ 2 + 2 * ε v ^ 2 := by
        nlinarith [sq_nonneg (⟪g, v⟫ - ε v)]
      have h3 : 0 ≤ ‖v‖ ^ 2 := by positivity
      calc (⟪g, v⟫ + ε v) ^ 2 * ‖v‖ ^ 2 ≤ (2 * ⟪g, v⟫ ^ 2 + 2 * ε v ^ 2) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h2 h3
        _ ≤ (2 * ⟪g, v⟫ ^ 2 + 2 * (a ^ 2 * ‖v‖ ^ 4)) * ‖v‖ ^ 2 := by
            gcongr
        _ = 2 * (⟪g, v⟫ ^ 2 * ‖v‖ ^ 2) + 2 * a ^ 2 * ‖v‖ ^ 6 := by ring
    have hBint : ∫ v, (2 * (⟪g, v⟫ ^ 2 * ‖v‖ ^ 2) + 2 * a ^ 2 * ‖v‖ ^ 6) ∂γ
        ≤ 2 * a ^ 2 * (d + 6) ^ 3 + 2 * (d + 4) * ‖g‖ ^ 2 := by
      rw [integral_add ((gm_int_inner_sq g 2).const_mul 2) (h6.const_mul _), integral_const_mul,
        integral_const_mul, gm_m3]
      have hmg := gm_mg (F := F) g
      have h3 : n * ((n + 2) * (n + 4)) ≤ (d + 6) ^ 3 := by
        have : n * ((n + 2) * (n + 4)) ≤ d * ((d + 2) * (d + 4)) := by
          have h0 : 0 ≤ n + 2 := by linarith
          have h1 : n * (n + 2) ≤ d * (d + 2) := by nlinarith
          nlinarith [mul_nonneg hn0 h0]
        nlinarith [sq_nonneg d]
      have h4 : ((n + 4) * ‖g‖ ^ 2) ≤ (d + 4) * ‖g‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h5 : 2 * a ^ 2 * (n * ((n + 2) * (n + 4))) ≤ 2 * a ^ 2 * (d + 6) ^ 3 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      nlinarith
    calc ∫⁻ v, ENNReal.ofReal (‖(⟪g, v⟫ + ε v) • v‖ ^ 2) ∂γ
        ≤ ∫⁻ v, ENNReal.ofReal (2 * (⟪g, v⟫ ^ 2 * ‖v‖ ^ 2) + 2 * a ^ 2 * ‖v‖ ^ 6) ∂γ :=
          lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hpt v)
      _ = ENNReal.ofReal (∫ v, (2 * (⟪g, v⟫ ^ 2 * ‖v‖ ^ 2) + 2 * a ^ 2 * ‖v‖ ^ 6) ∂γ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hB
            (Filter.Eventually.of_forall fun v => by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hBint

end gen

end ZMom

open ZMom ZORiem.RGD

theorem push_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (T : Submodule ℝ E) :
    (stdGaussian E).map (fun u => (T.orthogonalProjection u : T)) = stdGaussian T := by
  have hP : Continuous (fun u : E => (T.orthogonalProjection u : T)) :=
    T.orthogonalProjection.continuous
  apply Measure.ext_of_charFunDual
  ext L
  have hmap : (stdGaussian E).map (fun u => (T.orthogonalProjection u : T))
      = (stdGaussian E).map (⇑T.orthogonalProjection) := rfl
  rw [hmap, charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian]
  have h1 : ‖L.comp T.orthogonalProjection‖ ≤ ‖L‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := T.orthogonalProjection_norm_le
    nlinarith [norm_nonneg L, norm_nonneg T.orthogonalProjection]
  have h2 : ‖L‖ ≤ ‖L.comp T.orthogonalProjection‖ := by
    have hL : L = (L.comp T.orthogonalProjection).comp T.subtypeL := by
      ext t
      simp
    calc ‖L‖ = ‖(L.comp T.orthogonalProjection).comp T.subtypeL‖ := by rw [← hL]
      _ ≤ ‖L.comp T.orthogonalProjection‖ * ‖T.subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖L.comp T.orthogonalProjection‖ * 1 :=
          mul_le_mul_of_nonneg_left (Submodule.norm_subtypeL_le T) (norm_nonneg _)
      _ = _ := mul_one _
  rw [le_antisymm h1 h2]

theorem zo_core {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Set E) (d : ℕ) (hM : IsSubmanifold 1 d M)
    (R : E → E → E) (hR : IsRetraction M R)
    (f : E → ℝ) (hf : Differentiable ℝ f) (L : ℝ) (hL : 0 ≤ L)
    (hA21 : ∀ x ∈ M, ∀ η ∈ tangentSpace M x,
      |f (R x η) - f x - ⟪rgrad M f x, η⟫_ℝ| ≤ L / 2 * ‖η‖ ^ 2)
    (x : E) (hx : x ∈ M) (mu : ℝ) (hmu : 0 < mu) :
    Integrable (zoGrad M R f mu x) (stdGaussian E) ∧
    ‖∫ u₀, zoGrad M R f mu x u₀ ∂(stdGaussian E) - rgrad M f x‖ ≤
      (mu * L / 2) * ((d : ℝ) + 3) ^ ((3 : ℝ) / 2) ∧
    ∫⁻ u₀, ENNReal.ofReal (‖zoGrad M R f mu x u₀‖ ^ 2) ∂(stdGaussian E) ≤
      ENNReal.ofReal (2 * (mu * L / 2) ^ 2 * ((d : ℝ) + 6) ^ 3 + 2 * ((d : ℝ) + 4) * ‖rgrad M f x‖ ^ 2) := by
  classical
  set T := tangentSpace M x with hT
  have hdim : (Module.finrank ℝ T : ℝ) ≤ d := by
    exact_mod_cast tangent_finrank_le M d hM x hx
  have hrg : rgrad M f x ∈ T := by
    unfold ZORiem.RGD.rgrad
    exact Submodule.starProjection_apply_mem _ _
  let g : T := ⟨rgrad M f x, hrg⟩
  have hgn : ‖g‖ = ‖rgrad M f x‖ := rfl
  have hRx := (hR x hx).2.2.1
  have hRc : Continuous (fun η : T => R x η) := hRx.continuous
  let ε : T → ℝ := fun v =>
    (f (R x (mu • (v : E))) - f x - mu * ⟪rgrad M f x, (v : E)⟫_ℝ) / mu
  have hεc : Continuous ε := by
    have h1 : Continuous (fun v : T => R x (mu • (v : E))) := by
      have : Continuous (fun v : T => (mu • v : T)) := continuous_const_smul mu
      exact hRc.comp this
    have := hf.continuous
    show Continuous fun v : T => (f (R x (mu • (v : E))) - f x - mu * ⟪rgrad M f x, (v : E)⟫_ℝ) / mu
    refine Continuous.div_const ?_ _
    exact ((this.comp h1).sub continuous_const).sub
      (continuous_const.mul (by fun_prop))
  have hεb : ∀ v : T, |ε v| ≤ (mu * L / 2) * ‖v‖ ^ 2 := by
    intro v
    have h := hA21 x hx (mu • (v : E)) (T.smul_mem mu v.2)
    rw [inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
    show |(f (R x (mu • (v : E))) - f x - mu * ⟪rgrad M f x, (v : E)⟫_ℝ) / mu| ≤ _
    rw [abs_div, abs_of_pos hmu, div_le_iff₀ hmu]
    calc _ ≤ L / 2 * (mu ^ 2 * ‖(v : E)‖ ^ 2) := h
      _ = _ := by simp only [Submodule.coe_norm]; ring
  have hA := gm_abstract (F := T) g (mu * L / 2) (by positivity) ε hεc hεb (d : ℝ) hdim
  obtain ⟨hAint, hAbias, hAsq⟩ := hA
  -- G and the representation of zoGrad
  let G : T → T := fun v => (⟪g, v⟫ + ε v) • v
  have hGc : Continuous G := by
    have : Continuous fun v : T => ⟪g, v⟫ := by fun_prop
    exact (this.add hεc).smul continuous_id
  have hzo : ∀ u₀ : E, zoGrad M R f mu x u₀ = T.subtypeL (G (T.orthogonalProjection u₀)) := by
    intro u₀
    have hdir : ZORiem.RGD.dir M x u₀ = ((T.orthogonalProjection u₀ : T) : E) := rfl
    simp only [ZORiem.RGD.zoGrad, hdir]
    simp only [G, ε, Submodule.subtypeL_apply, Submodule.coe_smul]
    congr 1
    have : ⟪g, T.orthogonalProjection u₀⟫ = ⟪rgrad M f x, ((T.orthogonalProjection u₀ : T) : E)⟫_ℝ := rfl
    rw [this]
    field_simp
    ring
  have hPm : Measurable (fun u : E => (T.orthogonalProjection u : T)) :=
    T.orthogonalProjection.continuous.measurable
  have hmap := push_proj T
  have hZ : zoGrad M R f mu x = fun u₀ => T.subtypeL (G (T.orthogonalProjection u₀)) :=
    funext hzo
  have hGP : Integrable (fun u₀ : E => G (T.orthogonalProjection u₀)) (stdGaussian E) := by
    have h1 : Integrable G ((stdGaussian E).map (fun u => (T.orthogonalProjection u : T))) := by
      rw [hmap]; exact hAint
    exact (integrable_map_measure hGc.aestronglyMeasurable hPm.aemeasurable).mp h1
  have hint : ∫ u₀, G (T.orthogonalProjection u₀) ∂(stdGaussian E) = ∫ v, G v ∂(stdGaussian T) := by
    rw [← hmap, integral_map hPm.aemeasurable hGc.aestronglyMeasurable]
  refine ⟨?_, ?_, ?_⟩
  · rw [hZ]
    exact T.subtypeL.integrable_comp hGP
  · rw [hZ]
    simp only
    rw [ContinuousLinearMap.integral_comp_comm _ hGP, hint]
    have : rgrad M f x = T.subtypeL g := rfl
    rw [this, ← map_sub]
    simp only [Submodule.subtypeL_apply, Submodule.coe_norm]
    exact hAbias
  · have h1 : ∀ u₀ : E, ‖zoGrad M R f mu x u₀‖ = ‖G (T.orthogonalProjection u₀)‖ := by
      intro u₀; rw [hzo]; simp
    simp_rw [h1]
    have hmeas : Measurable (fun v : T => ENNReal.ofReal (‖G v‖ ^ 2)) := by fun_prop
    have : ∫⁻ u₀, ENNReal.ofReal (‖G (T.orthogonalProjection u₀)‖ ^ 2) ∂(stdGaussian E)
        = ∫⁻ v, ENNReal.ofReal (‖G v‖ ^ 2) ∂(stdGaussian T) := by
      rw [← hmap, lintegral_map hmeas hPm]
    rw [this]
    have h := hAsq
    rw [hgn] at h
    exact h

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Set E) (d : ℕ) (hM : IsSubmanifold 1 d M)
    (R : E → E → E) (hR : IsRetraction M R)
    (f : E → ℝ) (hf : Differentiable ℝ f) (L : ℝ) (hL : 0 ≤ L)
    (hA21 : ∀ x ∈ M, ∀ η ∈ tangentSpace M x,
      |f (R x η) - f x - ⟪rgrad M f x, η⟫_ℝ| ≤ L / 2 * ‖η‖ ^ 2)
    (x : E) (hx : x ∈ M) (mu : ℝ) (hmu : 0 < mu) :
    Integrable (zoGrad M R f mu x) (stdGaussian E) ∧
    ‖rgrad M f x‖ ^ 2 ≤
      2 * ‖∫ u₀, zoGrad M R f mu x u₀ ∂(stdGaussian E)‖ ^ 2 +
        mu ^ 2 / 2 * L ^ 2 * ((d : ℝ) + 6) ^ 3 := by
  obtain ⟨h1, h2, -⟩ := zo_core M d hM R hR f hf L hL hA21 x hx mu hmu
  refine ⟨h1, ?_⟩
  set m := ∫ u₀, zoGrad M R f mu x u₀ ∂(stdGaussian E)
  set r := rgrad M f x
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hsq : (((d : ℝ) + 3) ^ ((3 : ℝ) / 2)) ^ 2 = ((d : ℝ) + 3) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hb : ‖m - r‖ ^ 2 ≤ (mu * L / 2) ^ 2 * ((d : ℝ) + 3) ^ 3 := by
    calc ‖m - r‖ ^ 2 ≤ ((mu * L / 2) * ((d : ℝ) + 3) ^ ((3 : ℝ) / 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = (mu * L / 2) ^ 2 * ((d : ℝ) + 3) ^ 3 := by rw [mul_pow, hsq]
  have htri : ‖r‖ ≤ ‖m‖ + ‖m - r‖ := by
    have := norm_sub_le m (m - r)
    simpa using this
  have h3 : ‖r‖ ^ 2 ≤ 2 * ‖m‖ ^ 2 + 2 * ‖m - r‖ ^ 2 := by
    nlinarith [sq_nonneg (‖m‖ - ‖m - r‖), norm_nonneg r, norm_nonneg m, norm_nonneg (m - r)]
  have h4 : (mu * L / 2) ^ 2 * ((d : ℝ) + 3) ^ 3 ≤ (mu * L / 2) ^ 2 * ((d : ℝ) + 6) ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by positivity)
  nlinarith

