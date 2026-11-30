-- Prove2me | solution 1 for BosonicResources.lemma_C1
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T10:40:47.796836+00:00
-- url     : https://prove2.me/submissions/e4bdd2a3-8836-4741-87e1-9ea49eb656a8

import Mathlib
import Definitions.hex_74.hex_a8.Def_GaussianMatrix_basic
import Theorems.hex_88.hex_fc.Thm_GaussianMatrix_extreme_singular_values_deviation
import Theorems.hex_1d.hex_5c.Thm_GaussianMatrix_gaussian_concentration
import Theorems.hex_b4.hex_10.Thm_GaussianMatrix_frobenius_second_moment

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

noncomputable section

/-!
# Lemma C.1: a family of `2^{Ω(n²)}` well-separated column-orthonormal matrices

For every `n > 9`, with `s = ⌈n/9⌉`, there are `M ≥ 2^{c n²}` real `n × s` matrices `U_a` with `U_aᵀ U_a = 1` and
`‖U_aᵀ U_b‖_F² ≤ n/18` for `a ≠ b` (Ashtiani et al., J. ACM 2020, Lemma 6.4). We take `c = 10⁻⁶`.

Proof (random Gaussian frames + greedy selection).

* **Small `n`** (`9 < n < 1000`): `2^{c n²} ≤ 2`, and the two coordinate frames `[e_1 … e_s]`, `[e_{s+1} … e_{2s}]`
  (`2s ≤ n`) have `U_1ᵀ U_2 = 0` (`small_case`).
* **Large `n`** (`n ≥ 1000`, `large_case`). Let `G` be an `n × s` standard Gaussian matrix.
  1. *Orthonormalisation* (`exists_orthonormalize`, `Uof`): if `G` has trivial kernel, Gram–Schmidt on the columns
     gives `G = U T` with `Uᵀ U = 1` and `T` square; `Uof G` is such a `U`.
  2. *Comparison* (`frobSq_le_of_factor`, `pair_bound`): if `‖G x‖ ≥ σ ‖x‖` for all `x` (`σ > 0`), then `T` satisfies
     the same bound, hence so does `Tᵀ` (`lower_transpose`; `T` is square, so it is onto), and row by row
     `σ² ‖Vᵀ U‖_F² ≤ ‖Vᵀ U T‖_F² = ‖Vᵀ G‖_F²` for every `V`.
  3. *Good set* (`good_set`): `𝒢 = {σ_min(G) ≥ √n − √s − √n/10}` has probability `≥ 1 − 2e^{−n/200} ≥ 1/2`
     (extreme singular values), and on `𝒢`, `σ_min(G) ≥ (11/20)√n` (`sigma_num`, using `s ≤ n/9 + 1`).
  4. *Concentration* (`frame_tail`): for a fixed frame `V` (`Vᵀ V = 1`) the map `G ↦ ‖Vᵀ G‖_F` is `1`-Lipschitz
     for the Frobenius norm, and its mean is at most `√(E‖Vᵀ G‖_F²) = √(‖Vᵀ‖_F² ‖1_s‖_F²) = s`; so
     `P(‖Vᵀ G‖_F ≥ s + t) ≤ e^{−t²/2}`.
  5. *Bad pairs are rare*: for `a ∈ 𝒢` put `V = Uof a`. If `x ∈ 𝒢` and `‖Vᵀ Uof x‖_F² ≥ n/18`, then by 2.
     `‖Vᵀ x‖_F² ≥ (121/400) n · n/18 ≥ (s + n/100)²` (`thresh_num`), an event of probability
     `≤ e^{−n²/20000}` by 4.
  6. *Greedy* (`greedy`): since `⌈e^{n²/40000}⌉ · e^{−n²/20000} < 1/2 ≤ P(𝒢)` (`ennreal_bound`), one can pick
     `k = ⌈e^{n²/40000}⌉` points of `𝒢`, pairwise not bad: at each step the union of the bad sets of the points
     chosen so far does not cover `𝒢`. (A point is bad for itself, `‖UᵀU‖_F² = s ≥ n/18`, so the points are
     distinct.) Finally `2^{c n²} ≤ e^{n²/40000} ≤ k`.
-/

open GaussianMatrix

/-! ### Orthonormalisation -/

/-- A real matrix with trivial kernel factors as `U * T` with `Uᵀ U = 1` (Gram–Schmidt on the columns). -/
private lemma exists_orthonormalize {n s : ℕ} (G : Matrix (Fin n) (Fin s) ℝ)
    (hG : ∀ x : Fin s → ℝ, G *ᵥ x = 0 → x = 0) :
    ∃ (U : Matrix (Fin n) (Fin s) ℝ) (T : Matrix (Fin s) (Fin s) ℝ), Uᵀ * U = 1 ∧ G = U * T := by
  classical
  -- the columns, as vectors of Euclidean space
  set f : Fin s → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 (fun i => G i j) with hf
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : G *ᵥ c = 0 := by
      ext i
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) hc
      simp only [hf] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    exact fun j => congrFun (hG c h0) j
  set u : Fin s → EuclideanSpace ℝ (Fin n) := InnerProductSpace.gramSchmidtNormed ℝ f with hu
  have hon : Orthonormal ℝ u := InnerProductSpace.gramSchmidtNormed_orthonormal hli
  have hspan : ∀ j, f j ∈ Submodule.span ℝ (Set.range u) := by
    intro j
    rw [hu, InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt]
    exact Submodule.subset_span (Set.mem_range_self j)
  have hex : ∀ j, ∃ c : Fin s → ℝ, ∑ k, c k • u k = f j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan j)
  choose c hc using hex
  refine ⟨Matrix.of fun i k => u k i, Matrix.of fun k j => c j k, ?_, ?_⟩
  · ext k l
    have h1 := (orthonormal_iff_ite.mp hon) k l
    rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
    simp [PiLp.inner_apply, mul_comm]
  · ext i j
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) (hc j)
    simp only [hf] at h1
    rw [Matrix.mul_apply]
    simpa [mul_comm] using h1.symm

/-! ### Frobenius norm bookkeeping -/

private lemma frobSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frobSq_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobSq Aᵀ = frobSq A := by
  simp only [frobSq, Matrix.transpose_apply]
  exact Finset.sum_comm

private lemma frobSq_one (s : ℕ) : frobSq (1 : Matrix (Fin s) (Fin s) ℝ) = s := by
  simp [frobSq, Matrix.one_apply]

private lemma frobSq_eq_sum_row {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobSq A = ∑ i, (A i) ⬝ᵥ (A i) := by
  simp only [frobSq, dotProduct, pow_two]

private lemma frobSq_eq_sum_col {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobSq A = ∑ j, (fun i => A i j) ⬝ᵥ (fun i => A i j) := by
  rw [← frobSq_transpose, frobSq_eq_sum_row]
  rfl

private lemma trace_mul_transpose_eq_frobSq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : (A * Aᵀ).trace = frobSq A := by
  simp [Matrix.trace, Matrix.mul_apply, frobSq, pow_two]

private lemma dot_self_nonneg {m : Type*} [Fintype m] (x : m → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- An isometry `U` (`Uᵀ U = 1`) preserves the Euclidean norm. -/
private lemma isometry_dot {n s : ℕ} (U : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1)
    (y : Fin s → ℝ) : (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = y ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

/-- A co-isometry `Vᵀ` (`Vᵀ V = 1`) is a contraction. -/
private lemma coisometry_dot_le {n s : ℕ} (V : Matrix (Fin n) (Fin s) ℝ) (hV : Vᵀ * V = 1)
    (d : Fin n → ℝ) : (Vᵀ *ᵥ d) ⬝ᵥ (Vᵀ *ᵥ d) ≤ d ⬝ᵥ d := by
  set y := Vᵀ *ᵥ d with hy
  have h1 : d ⬝ᵥ (V *ᵥ y) = y ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h2 : (V *ᵥ y) ⬝ᵥ (V *ᵥ y) = y ⬝ᵥ y := isometry_dot V hV y
  have h3 : 0 ≤ (d - V *ᵥ y) ⬝ᵥ (d - V *ᵥ y) := dot_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (V *ᵥ y) d, h1, h2] at h3
  linarith

private lemma frobSq_coisometry_mul_le {n s m : ℕ} (V : Matrix (Fin n) (Fin s) ℝ)
    (hV : Vᵀ * V = 1) (D : Matrix (Fin n) (Fin m) ℝ) : frobSq (Vᵀ * D) ≤ frobSq D := by
  rw [frobSq_eq_sum_col, frobSq_eq_sum_col]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := coisometry_dot_le V hV (fun i => D i j)
  have h1 : (fun i => (Vᵀ * D) i j) = Vᵀ *ᵥ (fun i => D i j) := by
    ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [h1]
  exact h

/-- For a square matrix, a lower bound `‖T x‖ ≥ σ ‖x‖` passes to the transpose. -/
private lemma lower_transpose {s : ℕ} (T : Matrix (Fin s) (Fin s) ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hT : ∀ x : Fin s → ℝ, σ ^ 2 * (x ⬝ᵥ x) ≤ (T *ᵥ x) ⬝ᵥ (T *ᵥ x)) (w : Fin s → ℝ) :
    σ ^ 2 * (w ⬝ᵥ w) ≤ (Tᵀ *ᵥ w) ⬝ᵥ (Tᵀ *ᵥ w) := by
  have hinj : Function.Injective (Matrix.toLin' T) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [Matrix.toLin'_apply] at hx
    have h1 := hT x
    rw [hx, zero_dotProduct] at h1
    have h2 : x ⬝ᵥ x = 0 := by
      have h3 : 0 ≤ x ⬝ᵥ x := dot_self_nonneg x
      have h4 : 0 < σ ^ 2 := by positivity
      nlinarith
    exact dotProduct_self_eq_zero.mp h2
  have hsurj : Function.Surjective (Matrix.toLin' T) := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨x, hx⟩ := hsurj w
  rw [Matrix.toLin'_apply] at hx
  have h1 : w ⬝ᵥ w = (Tᵀ *ᵥ w) ⬝ᵥ x := by
    nth_rewrite 2 [← hx]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hcs : ((Tᵀ *ᵥ w) ⬝ᵥ x) ^ 2 ≤ ((Tᵀ *ᵥ w) ⬝ᵥ (Tᵀ *ᵥ w)) * (x ⬝ᵥ x) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Tᵀ *ᵥ w) x
    simpa [dotProduct, pow_two] using this
  have h2 : σ ^ 2 * (x ⬝ᵥ x) ≤ w ⬝ᵥ w := by
    have := hT x
    rwa [hx] at this
  have hw0 : 0 ≤ w ⬝ᵥ w := dot_self_nonneg w
  have hq0 : 0 ≤ (Tᵀ *ᵥ w) ⬝ᵥ (Tᵀ *ᵥ w) := dot_self_nonneg _
  have hx0 : 0 ≤ x ⬝ᵥ x := dot_self_nonneg x
  have hσ2 : 0 < σ ^ 2 := by positivity
  rcases hw0.eq_or_lt with hw | hw
  · rw [← hw, mul_zero]; exact hq0
  · rw [← h1] at hcs
    -- (w⬝w)^2 ≤ Q * (x⬝x) ≤ Q * (w⬝w) / σ^2
    have h3 : σ ^ 2 * (w ⬝ᵥ w) ^ 2 ≤ ((Tᵀ *ᵥ w) ⬝ᵥ (Tᵀ *ᵥ w)) * (w ⬝ᵥ w) := by
      calc σ ^ 2 * (w ⬝ᵥ w) ^ 2 ≤ σ ^ 2 * (((Tᵀ *ᵥ w) ⬝ᵥ (Tᵀ *ᵥ w)) * (x ⬝ᵥ x)) :=
            mul_le_mul_of_nonneg_left hcs hσ2.le
        _ = ((Tᵀ *ᵥ w) ⬝ᵥ (Tᵀ *ᵥ w)) * (σ ^ 2 * (x ⬝ᵥ x)) := by ring
        _ ≤ ((Tᵀ *ᵥ w) ⬝ᵥ (Tᵀ *ᵥ w)) * (w ⬝ᵥ w) := mul_le_mul_of_nonneg_left h2 hq0
    have h4 : (σ ^ 2 * (w ⬝ᵥ w)) * (w ⬝ᵥ w) ≤ ((Tᵀ *ᵥ w) ⬝ᵥ (Tᵀ *ᵥ w)) * (w ⬝ᵥ w) := by
      calc (σ ^ 2 * (w ⬝ᵥ w)) * (w ⬝ᵥ w) = σ ^ 2 * (w ⬝ᵥ w) ^ 2 := by ring
        _ ≤ _ := h3
    exact le_of_mul_le_mul_right h4 hw

/-- (O2): if `G = U T` with `Uᵀ U = 1` and `‖G x‖ ≥ σ ‖x‖`, then `σ ‖Vᵀ U‖_F ≤ ‖Vᵀ G‖_F`. -/
private lemma frobSq_le_of_factor {n s : ℕ} (G U V : Matrix (Fin n) (Fin s) ℝ)
    (T : Matrix (Fin s) (Fin s) ℝ) (hU : Uᵀ * U = 1) (hGT : G = U * T) (σ : ℝ) (hσ : 0 < σ)
    (hG : ∀ x : Fin s → ℝ, σ ^ 2 * (x ⬝ᵥ x) ≤ (G *ᵥ x) ⬝ᵥ (G *ᵥ x)) :
    σ ^ 2 * frobSq (Vᵀ * U) ≤ frobSq (Vᵀ * G) := by
  have hT : ∀ x : Fin s → ℝ, σ ^ 2 * (x ⬝ᵥ x) ≤ (T *ᵥ x) ⬝ᵥ (T *ᵥ x) := by
    intro x
    have h1 := hG x
    rwa [hGT, ← Matrix.mulVec_mulVec, isometry_dot U hU] at h1
  have hT' := lower_transpose T σ hσ hT
  rw [hGT, ← Matrix.mul_assoc, frobSq_eq_sum_row, frobSq_eq_sum_row, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (Vᵀ * U * T) i = Tᵀ *ᵥ ((Vᵀ * U) i) := by
    ext j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [h1]
  exact hT' _

/-- From the smallest singular value to a quadratic lower bound. -/
private lemma lowerBd_of_sMin {n s : ℕ} (A : Matrix (Fin n) (Fin s) ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (h : σ ≤ sMin A) (x : Fin s → ℝ) : σ ^ 2 * (x ⬝ᵥ x) ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  have hx0 : 0 ≤ x ⬝ᵥ x := dot_self_nonneg x
  have hq0 : 0 ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := dot_self_nonneg _
  rcases hx0.eq_or_lt with hx | hx
  · rw [← hx, mul_zero]; exact hq0
  · set r : ℝ := Real.sqrt (x ⬝ᵥ x) with hr
    have hr0 : 0 < r := Real.sqrt_pos.mpr hx
    have hr2 : r * r = x ⬝ᵥ x := Real.mul_self_sqrt hx0
    have hy : (r⁻¹ • x) ⬝ᵥ (r⁻¹ • x) = 1 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hr2]
      field_simp
    have hbdd : BddBelow (Set.range fun y : {y : Fin s → ℝ // y ⬝ᵥ y = 1} =>
        Real.sqrt ((A *ᵥ y.1) ⬝ᵥ (A *ᵥ y.1))) :=
      ⟨0, by rintro _ ⟨y, rfl⟩; exact Real.sqrt_nonneg _⟩
    have h1 : sMin A ≤ Real.sqrt ((A *ᵥ (r⁻¹ • x)) ⬝ᵥ (A *ᵥ (r⁻¹ • x))) :=
      ciInf_le hbdd ⟨r⁻¹ • x, hy⟩
    have h2 : (A *ᵥ (r⁻¹ • x)) ⬝ᵥ (A *ᵥ (r⁻¹ • x))
        = ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ x) := by
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hr2]
      field_simp
    rw [h2] at h1
    have h3 : σ ^ 2 ≤ ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) / (x ⬝ᵥ x) :=
      (Real.le_sqrt hσ (div_nonneg hq0 hx0)).mp (h.trans h1)
    rwa [le_div_iff₀ hx] at h3


/-! ### Triangle inequality for the Frobenius norm -/

private lemma frobNorm_eq_norm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A = ‖(WithLp.toLp 2 (fun p : m × n => A p.1 p.2) : EuclideanSpace ℝ (m × n))‖ := by
  rw [EuclideanSpace.norm_eq, frobNorm, frobSq, Fintype.sum_prod_type]
  simp

private lemma abs_frobNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    |frobNorm A - frobNorm B| ≤ frobNorm (A - B) := by
  rw [frobNorm_eq_norm, frobNorm_eq_norm, frobNorm_eq_norm]
  have h := abs_norm_sub_norm_le
    (WithLp.toLp 2 (fun p : m × n => A p.1 p.2) : EuclideanSpace ℝ (m × n))
    (WithLp.toLp 2 (fun p : m × n => B p.1 p.2) : EuclideanSpace ℝ (m × n))
  exact h

/-! ### Probability estimates -/

/-- `E h ≤ c` as soon as `E h² ≤ c²`. -/
private lemma mean_le_of_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (h : Ω → ℝ) (hint : Integrable h μ)
    (hint2 : Integrable (fun x => h x ^ 2) μ) (c : ℝ) (hc : 0 ≤ c)
    (hsq : ∫ x, h x ^ 2 ∂μ ≤ c ^ 2) : ∫ x, h x ∂μ ≤ c := by
  set m := ∫ x, h x ∂μ with hm
  have h0 : 0 ≤ ∫ x, (h x - m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have h1 : ∫ x, (h x - m) ^ 2 ∂μ = ∫ x, h x ^ 2 ∂μ - m ^ 2 := by
    have hrw : ∀ x, (h x - m) ^ 2 = h x ^ 2 - 2 * m * h x + m ^ 2 := fun x => by ring
    have e2 : Integrable (fun x => 2 * m * h x) μ := hint.const_mul _
    have e1 : Integrable (fun x => h x ^ 2 - 2 * m * h x) μ := hint2.sub e2
    simp_rw [hrw]
    rw [integral_add e1 (integrable_const _), integral_sub hint2 e2, integral_const_mul,
      integral_const, ← hm]
    simp
    ring
  have h2 : m ^ 2 ≤ c ^ 2 := by linarith
  exact le_of_sq_le_sq h2 hc

/-- Gaussian concentration of `‖Vᵀ G‖_F` around (an upper bound `s` for) its mean. -/
private lemma frame_tail {n s : ℕ} (hs : 0 < s) (V : Matrix (Fin n) (Fin s) ℝ) (hV : Vᵀ * V = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    (gaussianMatrix n s) {X | (s : ℝ) + t ≤ frobNorm (Vᵀ * Matrix.of X)}
      ≤ ENNReal.ofReal (Real.exp (-t ^ 2 / 2)) := by
  set h : (Fin n → Fin s → ℝ) → ℝ := fun X => frobNorm (Vᵀ * Matrix.of X) with hh
  have hLip : ∀ X Y, |h X - h Y| ≤ 1 * frobNorm (Matrix.of X - Matrix.of Y) := by
    intro X Y
    rw [one_mul]
    calc |h X - h Y| ≤ frobNorm (Vᵀ * Matrix.of X - Vᵀ * Matrix.of Y) := abs_frobNorm_sub_le _ _
      _ = frobNorm (Vᵀ * (Matrix.of X - Matrix.of Y)) := by rw [Matrix.mul_sub]
      _ ≤ frobNorm (Matrix.of X - Matrix.of Y) :=
          Real.sqrt_le_sqrt (frobSq_coisometry_mul_le V hV _)
  obtain ⟨hint, htail⟩ := gaussian_concentration h 1 one_pos hLip t ht
  have hV2 : frobSq Vᵀ = s := by
    rw [← trace_mul_transpose_eq_frobSq, Matrix.transpose_transpose, hV, Matrix.trace_one,
      Fintype.card_fin]
  have hsq : ∫ X, h X ^ 2 ∂(gaussianMatrix n s) = (s : ℝ) * s := by
    have h1 := frobenius_second_moment (p := n) (m := s) Vᵀ (1 : Matrix (Fin s) (Fin s) ℝ)
    rw [hV2, frobSq_one] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [hh, frobNorm, Matrix.mul_one]
    exact Real.sq_sqrt (frobSq_nonneg _)
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hint2 : Integrable (fun X => h X ^ 2) (gaussianMatrix n s) := by
    by_contra hni
    rw [integral_undef hni] at hsq
    have : (0 : ℝ) < (s : ℝ) * s := by positivity
    linarith
  have hmean : ∫ X, h X ∂(gaussianMatrix n s) ≤ s :=
    mean_le_of_sq _ h hint hint2 s hs'.le (by rw [hsq]; ring_nf; rfl)
  refine le_trans (measure_mono ?_) htail
  intro X hX
  have hX' : (s : ℝ) + t ≤ h X := hX
  show (∫ Y, h Y ∂(gaussianMatrix n s)) + 1 * t ≤ h X
  linarith

/-- The set of matrices with a large smallest singular value has measure at least `1/2`. -/
private lemma good_set (n s : ℕ) (hs : 1 ≤ s) (hn : 1000 ≤ n) :
    (2⁻¹ : ℝ≥0∞) ≤ (gaussianMatrix n s)
      {A | Real.sqrt n - Real.sqrt s - Real.sqrt n / 10 ≤ sMin (Matrix.of A)} := by
  have h := extreme_singular_values_deviation (N := n) (n := s) hs (Real.sqrt n / 10)
    (by positivity)
  have hnum : ENNReal.ofReal (2 * Real.exp (-(Real.sqrt n / 10) ^ 2 / 2)) ≤ 2⁻¹ := by
    have h1 : (Real.sqrt n / 10) ^ 2 = n / 100 := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; norm_num
    have h2 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (5 : ℝ) ≤ Real.exp (n / 200) := by
      have := Real.add_one_le_exp ((n : ℝ) / 200)
      linarith
    have h4 : Real.exp (-(Real.sqrt n / 10) ^ 2 / 2) = (Real.exp (n / 200))⁻¹ := by
      rw [h1, ← Real.exp_neg]; congr 1; ring
    have h5 : 2 * Real.exp (-(Real.sqrt n / 10) ^ 2 / 2) ≤ 2⁻¹ := by
      rw [h4]
      have : (Real.exp (n / 200))⁻¹ ≤ 5⁻¹ := inv_anti₀ (by norm_num) h3
      linarith
    calc ENNReal.ofReal (2 * Real.exp (-(Real.sqrt n / 10) ^ 2 / 2))
        ≤ ENNReal.ofReal 2⁻¹ := ENNReal.ofReal_le_ofReal h5
      _ = 2⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
    _ ≤ 1 - ENNReal.ofReal (2 * Real.exp (-(Real.sqrt n / 10) ^ 2 / 2)) :=
        tsub_le_tsub_left hnum 1
    _ ≤ _ := h
    _ ≤ _ := by
        refine measure_mono ?_
        rintro A ⟨hA, -⟩
        exact hA


/-! ### The orthonormalised frame of a matrix -/

/-- An orthonormal frame `U` with `G = U T` (an arbitrary matrix if there is none). -/
private def Uof {n s : ℕ} (G : Fin n → Fin s → ℝ) : Matrix (Fin n) (Fin s) ℝ :=
  Classical.epsilon fun U : Matrix (Fin n) (Fin s) ℝ =>
    Uᵀ * U = 1 ∧ ∃ T : Matrix (Fin s) (Fin s) ℝ, Matrix.of G = U * T

private lemma Uof_spec {n s : ℕ} (G : Fin n → Fin s → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hG : σ ≤ sMin (Matrix.of G)) :
    (Uof G)ᵀ * Uof G = 1 ∧ ∃ T : Matrix (Fin s) (Fin s) ℝ, Matrix.of G = Uof G * T := by
  have hker : ∀ x : Fin s → ℝ, Matrix.of G *ᵥ x = 0 → x = 0 := by
    intro x hx
    have h1 := lowerBd_of_sMin (Matrix.of G) σ hσ.le hG x
    rw [hx, zero_dotProduct] at h1
    have h2 : x ⬝ᵥ x = 0 := by
      have h3 : 0 ≤ x ⬝ᵥ x := dot_self_nonneg x
      have h4 : 0 < σ ^ 2 := by positivity
      nlinarith
    exact dotProduct_self_eq_zero.mp h2
  obtain ⟨U, T, hU, hT⟩ := exists_orthonormalize (Matrix.of G) hker
  exact Classical.epsilon_spec (p := fun U : Matrix (Fin n) (Fin s) ℝ =>
    Uᵀ * U = 1 ∧ ∃ T : Matrix (Fin s) (Fin s) ℝ, Matrix.of G = U * T) ⟨U, hU, T, hT⟩

/-- (O2) for the chosen frame. -/
private lemma pair_bound {n s : ℕ} (σ : ℝ) (hσ : 0 < σ) (V : Matrix (Fin n) (Fin s) ℝ)
    (x : Fin n → Fin s → ℝ) (hx : σ ≤ sMin (Matrix.of x)) :
    σ ^ 2 * frobSq (Vᵀ * Uof x) ≤ frobSq (Vᵀ * Matrix.of x) := by
  obtain ⟨hU, T, hT⟩ := Uof_spec x σ hσ hx
  exact frobSq_le_of_factor (Matrix.of x) (Uof x) V T hU hT σ hσ
    (lowerBd_of_sMin _ σ hσ.le hx)

/-! ### Greedy selection -/

private lemma greedy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (G : Set Ω)
    (Bad : Ω → Ω → Prop) (hrefl : ∀ a ∈ G, Bad a a) (hsymm : ∀ a b, Bad a b → Bad b a)
    (ε : ℝ≥0∞) (hball : ∀ a ∈ G, μ {x | x ∈ G ∧ Bad a x} ≤ ε) :
    ∀ k : ℕ, (k : ℝ≥0∞) * ε < μ G →
      ∃ S : Finset Ω, S.card = k ∧ (∀ a ∈ S, a ∈ G) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ Bad a b := by
  classical
  intro k
  induction k with
  | zero => intro _; exact ⟨∅, by simp⟩
  | succ k ih =>
    intro hk
    have hk' : (k : ℝ≥0∞) * ε < μ G := by
      refine lt_of_le_of_lt ?_ hk
      gcongr
      exact Nat.le_succ k
    obtain ⟨S, hcard, hSG, hsep⟩ := ih hk'
    have hU : μ (⋃ a ∈ S, {x | x ∈ G ∧ Bad a x}) ≤ (k : ℝ≥0∞) * ε := by
      calc μ (⋃ a ∈ S, {x | x ∈ G ∧ Bad a x}) ≤ ∑ a ∈ S, μ {x | x ∈ G ∧ Bad a x} :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _a ∈ S, ε := Finset.sum_le_sum fun a ha => hball a (hSG a ha)
        _ = (k : ℝ≥0∞) * ε := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hne : ¬ G ⊆ ⋃ a ∈ S, {x | x ∈ G ∧ Bad a x} := by
      intro hsub
      exact absurd ((measure_mono hsub).trans hU) (not_le.mpr hk')
    obtain ⟨x, hxG, hxU'⟩ := Set.not_subset.mp hne
    have hxU : ∀ a ∈ S, ¬ Bad a x := by
      intro a ha hcon
      exact hxU' (Set.mem_biUnion ha ⟨hxG, hcon⟩)
    have hxS : x ∉ S := fun hx => hxU x hx (hrefl x hxG)
    refine ⟨insert x S, by rw [Finset.card_insert_of_notMem hxS, hcard], ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with h | h
      · rw [h]; exact hxG
      · exact hSG a h
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with h | h <;> rcases Finset.mem_insert.mp hb with h' | h'
      · exact absurd (h.trans h'.symm) hab
      · rw [h]; exact fun hbad => hxU b h' (hsymm _ _ hbad)
      · rw [h']; exact hxU a h
      · exact hsep a h b h' hab

/-! ### Numerical facts -/

private lemma sigma_num (n s : ℝ) (hn : 1000 ≤ n) (hs : s ≤ n / 9 + 1) :
    (11 / 20 : ℝ) * Real.sqrt n ≤ Real.sqrt n - Real.sqrt s - Real.sqrt n / 10 := by
  have h1 : Real.sqrt s ≤ (7 / 20 : ℝ) * Real.sqrt n := by
    have h2 : s ≤ (7 / 20 : ℝ) ^ 2 * n := by norm_num; linarith
    calc Real.sqrt s ≤ Real.sqrt ((7 / 20 : ℝ) ^ 2 * n) := Real.sqrt_le_sqrt h2
      _ = (7 / 20 : ℝ) * Real.sqrt n := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  linarith

private lemma thresh_num (n s F : ℝ) (hn : 1000 ≤ n) (hs0 : 0 ≤ s) (hs : s ≤ n / 9 + 1)
    (hF : ((11 / 20 : ℝ) * Real.sqrt n) ^ 2 * (n / 18) ≤ F) :
    (s + n / 100) ^ 2 ≤ F := by
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have h1 : ((11 / 20 : ℝ) * Real.sqrt n) ^ 2 = 121 / 400 * n := by
    rw [mul_pow, Real.sq_sqrt hn0]; norm_num
  rw [h1] at hF
  have h2 : s + n / 100 ≤ 1099 / 9000 * n := by linarith
  have h3 : 0 ≤ s + n / 100 := by positivity
  have h4 : (s + n / 100) ^ 2 ≤ (1099 / 9000 * n) ^ 2 := pow_le_pow_left₀ h3 h2 2
  nlinarith [sq_nonneg n]

private lemma ceil_bound (y : ℝ) (hy : 4 ≤ y) :
    (⌈Real.exp y⌉₊ : ℝ) * Real.exp (-(2 * y)) < 2⁻¹ := by
  have hE5 : 5 ≤ Real.exp y := by
    have := Real.add_one_le_exp y
    linarith
  have h1 : Real.exp (-(2 * y)) = (Real.exp y ^ 2)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    norm_num
  have h2 : (⌈Real.exp y⌉₊ : ℝ) < Real.exp y + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  rw [h1, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  nlinarith

private lemma ennreal_bound (y : ℝ) (hy : 4 ≤ y) :
    ((⌈Real.exp y⌉₊ : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(2 * y))) < 2⁻¹ := by
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), h2,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  exact ceil_bound y hy

private lemma two_rpow_le_exp (n : ℝ) :
    (2 : ℝ) ^ (1 / 1000000 * n ^ 2) ≤ Real.exp (n ^ 2 / 40000) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  have h1 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have h2 : 0 ≤ n ^ 2 := sq_nonneg n
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) h2]

private lemma two_rpow_le_two (n : ℝ) (h0 : 0 ≤ n) (hn : n ≤ 1000) :
    (2 : ℝ) ^ (1 / 1000000 * n ^ 2) ≤ 2 := by
  have h1 : 1 / 1000000 * n ^ 2 ≤ 1 := by nlinarith
  calc (2 : ℝ) ^ (1 / 1000000 * n ^ 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    _ = 2 := Real.rpow_one 2

/-! ### The large case: random frames and greedy selection -/

private lemma large_case (n s : ℕ) (hn : 1000 ≤ n) (hs1 : (n : ℝ) / 9 ≤ s)
    (hs2 : (s : ℝ) ≤ n / 9 + 1) :
    ∃ M : ℕ, Real.exp ((n : ℝ) ^ 2 / 40000) ≤ M ∧
      ∃ U : Fin M → Matrix (Fin n) (Fin s) ℝ,
        (∀ a, (U a)ᵀ * U a = 1) ∧
        ∀ a b, a ≠ b → frobSq ((U a)ᵀ * U b) ≤ (n : ℝ) / 18 := by
  classical
  have hn' : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 1 ≤ s := by
    have : (0 : ℝ) < s := by linarith
    exact_mod_cast this
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = (11 / 20 : ℝ) * Real.sqrt n := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσdef]; positivity
  set 𝒢 : Set (Fin n → Fin s → ℝ) :=
    {A | Real.sqrt n - Real.sqrt s - Real.sqrt n / 10 ≤ sMin (Matrix.of A)} with h𝒢
  have hμ𝒢 : (2⁻¹ : ℝ≥0∞) ≤ (gaussianMatrix n s) 𝒢 := good_set n s hs0 hn
  have hG : ∀ A ∈ 𝒢, σ ≤ sMin (Matrix.of A) := by
    intro A hA
    rw [hσdef]
    exact (sigma_num n s hn' hs2).trans hA
  have hone : ∀ A ∈ 𝒢, (Uof A)ᵀ * Uof A = 1 := fun A hA => (Uof_spec A σ hσ (hG A hA)).1
  set Bad : (Fin n → Fin s → ℝ) → (Fin n → Fin s → ℝ) → Prop :=
    fun a b => (n : ℝ) / 18 ≤ frobSq ((Uof a)ᵀ * Uof b) with hBad
  have hrefl : ∀ a ∈ 𝒢, Bad a a := by
    intro a ha
    show (n : ℝ) / 18 ≤ frobSq ((Uof a)ᵀ * Uof a)
    rw [hone a ha, frobSq_one]
    linarith
  have hsymm : ∀ a b, Bad a b → Bad b a := by
    intro a b hab
    show (n : ℝ) / 18 ≤ frobSq ((Uof b)ᵀ * Uof a)
    have : (Uof b)ᵀ * Uof a = ((Uof a)ᵀ * Uof b)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [this, frobSq_transpose]
    exact hab
  have hball : ∀ a ∈ 𝒢, (gaussianMatrix n s) {x | x ∈ 𝒢 ∧ Bad a x}
      ≤ ENNReal.ofReal (Real.exp (-(2 * ((n : ℝ) ^ 2 / 40000)))) := by
    intro a ha
    have htail := frame_tail hs0 (Uof a) (hone a ha) ((n : ℝ) / 100) (by positivity)
    have he : -((n : ℝ) / 100) ^ 2 / 2 = -(2 * ((n : ℝ) ^ 2 / 40000)) := by ring
    rw [he] at htail
    refine le_trans (measure_mono ?_) htail
    rintro x ⟨hx, hbad⟩
    have h1 := pair_bound σ hσ (Uof a) x (hG x hx)
    have h2 : σ ^ 2 * ((n : ℝ) / 18) ≤ frobSq ((Uof a)ᵀ * Matrix.of x) :=
      le_trans (mul_le_mul_of_nonneg_left hbad (sq_nonneg σ)) h1
    rw [hσdef] at h2
    show (s : ℝ) + (n : ℝ) / 100 ≤ frobNorm ((Uof a)ᵀ * Matrix.of x)
    exact Real.le_sqrt_of_sq_le (thresh_num n s _ hn' (Nat.cast_nonneg s) hs2 h2)
  have hk : ((⌈Real.exp ((n : ℝ) ^ 2 / 40000)⌉₊ : ℕ) : ℝ≥0∞)
      * ENNReal.ofReal (Real.exp (-(2 * ((n : ℝ) ^ 2 / 40000)))) < (gaussianMatrix n s) 𝒢 :=
    lt_of_lt_of_le (ennreal_bound _ (by nlinarith)) hμ𝒢
  obtain ⟨S, hcard, hSG, hsep⟩ := greedy (gaussianMatrix n s) 𝒢 Bad hrefl hsymm _ hball _ hk
  refine ⟨S.card, ?_, fun i => Uof (S.equivFin.symm i).1, ?_, ?_⟩
  · rw [hcard]; exact Nat.le_ceil _
  · intro i
    exact hone _ (hSG _ (S.equivFin.symm i).2)
  · intro i j hij
    have hne : (S.equivFin.symm i).1 ≠ (S.equivFin.symm j).1 := by
      intro h
      exact hij (S.equivFin.symm.injective (Subtype.ext h))
    have := hsep _ (S.equivFin.symm i).2 _ (S.equivFin.symm j).2 hne
    exact (not_le.mp this).le

/-! ### The small case: two coordinate frames -/

/-- The `0/1` matrix of a map `e : σ → κ`. -/
private def extM {σ κ : Type*} [DecidableEq κ] (e : σ → κ) : Matrix κ σ ℝ :=
  Matrix.of fun k c => if k = e c then 1 else 0

private lemma extM_transpose_mul {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ]
    [DecidableEq κ] (e : σ → κ) (he : Function.Injective e) :
    (extM e)ᵀ * extM e = 1 := by
  ext c c'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, extM, Matrix.of_apply, Matrix.one_apply]
  by_cases h : c = c'
  · subst h; simp
  · have : e c' ≠ e c := fun h' => h (he h').symm
    simp [h, this]

private lemma extM_transpose_mul_disjoint {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq κ]
    (e e' : σ → κ) (h : ∀ c c', e c ≠ e' c') : (extM e)ᵀ * extM e' = 0 := by
  ext c c'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, extM, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = e c
  · have : k ≠ e' c' := fun h' => h c c' (hk.symm.trans h')
    simp [this]
  · simp [hk]

private lemma frobSq_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobSq (0 : Matrix m n ℝ) = 0 := by
  simp [frobSq]

private lemma small_case (n s : ℕ) (h2s : s + s ≤ n) :
    ∃ U : Fin 2 → Matrix (Fin n) (Fin s) ℝ,
      (∀ a, (U a)ᵀ * U a = 1) ∧ ∀ a b, a ≠ b → frobSq ((U a)ᵀ * U b) ≤ (n : ℝ) / 18 := by
  let e₁ : Fin s → Fin n := fun i => ⟨i.1, by omega⟩
  let e₂ : Fin s → Fin n := fun i => ⟨s + i.1, by omega⟩
  have he₁ : Function.Injective e₁ := by
    intro i j h
    have := congrArg Fin.val h
    exact Fin.ext (by simpa [e₁] using this)
  have he₂ : Function.Injective e₂ := by
    intro i j h
    have := congrArg Fin.val h
    exact Fin.ext (by simpa [e₂] using this)
  have hd : ∀ c c', e₁ c ≠ e₂ c' := by
    intro c c' h
    have := congrArg Fin.val h
    simp only [e₁, e₂] at this
    omega
  have hn0 : (0 : ℝ) ≤ (n : ℝ) / 18 := by positivity
  refine ⟨fun a => if a = 0 then extM e₁ else extM e₂, ?_, ?_⟩
  · intro a
    by_cases ha : a = 0
    · simp only [ha, if_true]; exact extM_transpose_mul e₁ he₁
    · simp only [ha, if_false]; exact extM_transpose_mul e₂ he₂
  · intro a b hab
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => hab (ha.trans hb.symm)
      simp only [ha, hb, if_true, if_false]
      rw [extM_transpose_mul_disjoint e₁ e₂ hd, frobSq_zero]
      exact hn0
    · have hb : b = 0 := by
        fin_cases a <;> fin_cases b <;> simp_all
      simp only [ha, hb, if_true, if_false]
      rw [extM_transpose_mul_disjoint e₂ e₁ (fun c c' h => hd c' c h.symm), frobSq_zero]
      exact hn0

/-! ### The theorem -/

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 9 < n →
      ∃ M : ℕ, (2 : ℝ) ^ (c * (n : ℝ) ^ 2) ≤ M ∧
        ∃ U : Fin M → Matrix (Fin n) (Fin ⌈(n : ℝ) / 9⌉₊) ℝ,
          (∀ a, (U a)ᵀ * U a = 1) ∧
          ∀ a b, a ≠ b → (((U a)ᵀ * U b) * ((U a)ᵀ * U b)ᵀ).trace ≤ (n : ℝ) / 18 := by
  refine ⟨1 / 1000000, by norm_num, fun n hn => ?_⟩
  have hs1 : (n : ℝ) / 9 ≤ (⌈(n : ℝ) / 9⌉₊ : ℝ) := Nat.le_ceil _
  have hs2 : ((⌈(n : ℝ) / 9⌉₊ : ℕ) : ℝ) < (n : ℝ) / 9 + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  by_cases hbig : 1000 ≤ n
  · obtain ⟨M, hM, U, hU1, hU2⟩ := large_case n _ hbig hs1 hs2.le
    refine ⟨M, (two_rpow_le_exp n).trans hM, U, hU1, fun a b hab => ?_⟩
    rw [trace_mul_transpose_eq_frobSq]
    exact hU2 a b hab
  · have h2s : ⌈(n : ℝ) / 9⌉₊ + ⌈(n : ℝ) / 9⌉₊ ≤ n := by
      have h9 : 9 * ⌈(n : ℝ) / 9⌉₊ < n + 9 := by
        have : (9 : ℝ) * (⌈(n : ℝ) / 9⌉₊ : ℝ) < (n : ℝ) + 9 := by linarith
        exact_mod_cast this
      omega
    obtain ⟨U, hU1, hU2⟩ := small_case n _ h2s
    have hn1000 : (n : ℝ) ≤ 1000 := by
      have : n ≤ 1000 := by omega
      exact_mod_cast this
    refine ⟨2, ?_, U, hU1, fun a b hab => ?_⟩
    · have := two_rpow_le_two n (Nat.cast_nonneg n) hn1000
      simpa using this
    · rw [trace_mul_transpose_eq_frobSq]
      exact hU2 a b hab

end
