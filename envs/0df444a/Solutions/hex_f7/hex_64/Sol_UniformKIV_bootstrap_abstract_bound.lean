-- Prove2me | solution 1 for UniformKIV.bootstrap_abstract_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:17:16.820551+00:00
-- url     : https://prove2.me/submissions/a1f2af94-8599-4950-b8cf-7b9d1211854b

import Mathlib
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Theorems.hex_af.hex_e1.Thm_UniformKIV_powers_stormer
import Theorems.hex_9c.hex_83.Thm_UniformKIV_kernel_gluing
import Theorems.hex_de.hex_79.Thm_UniformKIV_gaussian_norm_upper_tail

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV
open scoped MatrixOrder
open Matrix

namespace UniformKIV.PB1

open Complex

lemma integral_sq_gaussianReal (v : NNReal) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have h := variance_id_gaussianReal (μ := (0 : ℝ)) (v := v)
  rw [variance_of_integral_eq_zero aemeasurable_id integral_id_gaussianReal] at h
  simpa using h

lemma integrable_sq_gaussianReal (v : NNReal) : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal 2).integrable_sq

variable {n : ℕ}

instance multLaw_prob : IsProbabilityMeasure (multLaw n) := by
  unfold multLaw; infer_instance

/-- A linear form in the multipliers. -/
noncomputable def lin (c : Fin n → Fin n → ℝ) (h : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * h i j

lemma lin_cont (c : Fin n → Fin n → ℝ) : Continuous (lin c) := by
  unfold lin; fun_prop

/-- `Σ c²` as a nonnegative real. -/
noncomputable def sq2 (c : Fin n → Fin n → ℝ) : NNReal :=
  ⟨∑ i, ∑ j, c i j ^ 2, by positivity⟩

lemma lin_law (c : Fin n → Fin n → ℝ) : (multLaw n).map (lin c) = gaussianReal 0 (sq2 c) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, integral_map (lin_cont c).measurable.aemeasurable (by fun_prop),
    charFun_gaussianReal]
  have e : ∀ h : Fin n → Fin n → ℝ, cexp (↑t * ↑(lin c h) * I) =
      ∏ i, ∏ j, cexp (↑(t * c i j) * ↑(h i j) * I) := by
    intro h
    have : ↑t * ↑(lin c h) * I = ∑ i, ∑ j, ↑(t * c i j) * ↑(h i j) * I := by
      simp only [lin, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.exp_sum]
  simp_rw [e]
  unfold multLaw
  rw [integral_fintype_prod_eq_prod (fun i (x : Fin n → ℝ) => ∏ j, cexp (↑(t * c i j) * ↑(x j) * I))]
  rw [Finset.prod_congr rfl (fun i _ =>
    integral_fintype_prod_eq_prod (fun j (x : ℝ) => cexp (↑(t * c i j) * ↑x * I))
      (μ := fun _ => gaussianReal 0 1))]
  have e2 : ∀ s : ℝ, ∫ x, cexp (↑s * ↑x * I) ∂gaussianReal 0 1 = cexp (-(↑s ^ 2 / 2)) := by
    intro s
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1; push_cast; ring
  simp_rw [e2, ← Complex.exp_sum]
  congr 1
  rw [show ((sq2 c : ℝ) : ℂ) = ((∑ i, ∑ j, c i j ^ 2 : ℝ) : ℂ) from rfl]
  push_cast
  rw [mul_zero, zero_mul, zero_sub, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma lin_sq_int (c : Fin n → Fin n → ℝ) : Integrable (fun h => lin c h ^ 2) (multLaw n) := by
  have hm := (lin_cont c).measurable
  have := integrable_sq_gaussianReal (sq2 c)
  rw [← lin_law c] at this
  exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable hm.aemeasurable).1 this

lemma lin_sq_integral (c : Fin n → Fin n → ℝ) :
    ∫ h, lin c h ^ 2 ∂(multLaw n) = ∑ i, ∑ j, c i j ^ 2 := by
  have hm := (lin_cont c).measurable
  have e : ∫ h, lin c h ^ 2 ∂(multLaw n) = ∫ x, x ^ 2 ∂((multLaw n).map (lin c)) :=
    (integral_map hm.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
  rw [e, lin_law, integral_sq_gaussianReal]; rfl

lemma lin_add (a b : Fin n → Fin n → ℝ) (h : Fin n → Fin n → ℝ) :
    lin (a + b) h = lin a h + lin b h := by
  simp only [lin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma lin_sub (a b : Fin n → Fin n → ℝ) (h : Fin n → Fin n → ℝ) :
    lin (a - b) h = lin a h - lin b h := by
  simp only [lin, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma lin_mul_eq (a b : Fin n → Fin n → ℝ) (h : Fin n → Fin n → ℝ) :
    lin a h * lin b h = (lin (a + b) h ^ 2 - lin (a - b) h ^ 2) / 4 := by
  rw [lin_add, lin_sub]; ring

lemma lin_mul_int (a b : Fin n → Fin n → ℝ) :
    Integrable (fun h => lin a h * lin b h) (multLaw n) := by
  simp_rw [lin_mul_eq]
  exact ((lin_sq_int _).sub (lin_sq_int _)).div_const 4

lemma lin_mul_integral (a b : Fin n → Fin n → ℝ) :
    ∫ h, lin a h * lin b h ∂(multLaw n) = ∑ i, ∑ j, a i j * b i j := by
  simp_rw [lin_mul_eq]
  rw [integral_div, integral_sub (lin_sq_int _) (lin_sq_int _), lin_sq_integral, lin_sq_integral]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The unit coefficient array at `(i, j)`. -/
noncomputable def unit (i j : Fin n) : Fin n → Fin n → ℝ := fun k l => if k = i ∧ l = j then 1 else 0

lemma lin_unit (i j : Fin n) (h : Fin n → Fin n → ℝ) : lin (unit i j) h = h i j := by
  simp only [lin, unit, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma inner_bsum (w : Fin n → Fin n → E) (h : Fin n → Fin n → ℝ) (y : E) :
    ⟪∑ i, ∑ j, h i j • w i j, y⟫_ℝ = lin (fun i j => ⟪w i j, y⟫_ℝ) h := by
  simp only [lin, sum_inner, inner_smul_left, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `E‖Σ h_{ij} w_{ij}‖² = Σ ‖w_{ij}‖²` for i.i.d. standard Gaussian multipliers. -/
lemma bsum_sq_integral (w : Fin n → Fin n → E) :
    ∫ h, ‖∑ i, ∑ j, h i j • w i j‖ ^ 2 ∂(multLaw n) = ∑ i, ∑ j, ‖w i j‖ ^ 2 := by
  have e : ∀ h : Fin n → Fin n → ℝ, ‖∑ i, ∑ j, h i j • w i j‖ ^ 2 =
      ∑ i, ∑ j, lin (unit i j) h * lin (fun k l => ⟪w i j, w k l⟫_ℝ) h := by
    intro h
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real, lin_unit, real_inner_comm, inner_bsum]
    congr 1
    simp only [lin]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_comm]
  simp_rw [e]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => lin_mul_int _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => lin_mul_int _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lin_mul_integral, ← real_inner_self_eq_norm_sq]
  simp only [unit, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · simp

end UniformKIV.PB1

namespace UniformKIV.PB1

open Complex

section Coords

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coordinates with respect to a finite family: `z ↦ (⟪v a, z⟫)_a`. -/
noncomputable def cP {k : ℕ} (v : Fin k → H) : H →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i => innerSL ℝ (v i))

lemma cP_apply {k : ℕ} (v : Fin k → H) (z : H) (i : Fin k) : cP v z i = ⟪v i, z⟫_ℝ := by
  simp [cP]

/-- Synthesis `t ↦ Σ_a t_a v_a`. -/
noncomputable def embf {k : ℕ} (v : Fin k → H) (t : Fin k → ℝ) : H := ∑ a, t a • v a

lemma inner_embf {k : ℕ} (v : Fin k → H) (t : Fin k → ℝ) (z : H) :
    ⟪embf v t, z⟫_ℝ = ∑ a, t a * ⟪v a, z⟫_ℝ := by
  simp only [embf, sum_inner, inner_smul_left, RCLike.conj_to_real]

lemma inner_cP {k : ℕ} (v : Fin k → H) (t : EuclideanSpace ℝ (Fin k)) (z : H) :
    ⟪cP v z, t⟫_ℝ = ⟪embf v t, z⟫_ℝ := by
  rw [inner_embf, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cP_apply]
  simp [mul_comm]

lemma embf_cP {k : ℕ} (v : Fin k → H) (z : H) : embf v (cP v z) = ∑ a, ⟪v a, z⟫_ℝ • v a := by
  simp only [embf, cP_apply]

lemma norm_embf {k : ℕ} {v : Fin k → H} (hv : Orthonormal ℝ v) (t : EuclideanSpace ℝ (Fin k)) :
    ‖embf v t‖ = ‖t‖ := by
  have h1 : ‖embf v t‖ ^ 2 = ∑ a, t a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_embf]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [embf, hv.inner_right_sum _ (Finset.mem_univ a), sq]
  have h2 : ‖t‖ ^ 2 = ∑ a, t a ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have := h1.trans h2.symm
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

end Coords

section Boot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The bootstrap process. -/
noncomputable def Gb {n : ℕ} (u : Fin n → H) (h : Fin n → Fin n → ℝ) : H :=
  (n : ℝ)⁻¹ • ∑ i, ∑ j, (h i j / Real.sqrt 2) • (u i - u j)

/-- Its coefficient vectors. -/
noncomputable def wv {n : ℕ} (u : Fin n → H) (i j : Fin n) : H :=
  ((n : ℝ)⁻¹ / Real.sqrt 2) • (u i - u j)

lemma Gb_eq {n : ℕ} (u : Fin n → H) (h : Fin n → Fin n → ℝ) :
    Gb u h = ∑ i, ∑ j, h i j • wv u i j := by
  simp only [Gb, wv, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1; ring

lemma Gb_cont {n : ℕ} : Continuous fun p : (Fin n → H) × (Fin n → Fin n → ℝ) => Gb p.1 p.2 := by
  unfold Gb; fun_prop

/-- `Σ_{ij} (p_i - p_j)² = 2 n Σ p_i² - 2 (Σ p_i)²`. -/
lemma sum_sq_diff {n : ℕ} (p : Fin n → ℝ) :
    ∑ i, ∑ j, (p i - p j) ^ 2 = 2 * n * ∑ i, p i ^ 2 - 2 * (∑ i, p i) ^ 2 := by
  have e : ∀ i, ∑ j, (p i - p j) ^ 2 = n * p i ^ 2 + ∑ j, p j ^ 2 - 2 * p i * ∑ j, p j := by
    intro i
    have : ∀ j, (p i - p j) ^ 2 = p i ^ 2 + p j ^ 2 - 2 * p i * p j := fun j => by ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

lemma Q1 {n : ℕ} (hn : 1 ≤ n) (u : Fin n → H) (y : H) :
    ∑ i, ∑ j, ⟪wv u i j, y⟫_ℝ ^ 2 =
      (n : ℝ)⁻¹ * ∑ i, ⟪y, u i⟫_ℝ ^ 2 - ⟪y, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := (by exact_mod_cast hn)
    exact this.ne'
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : ∀ i j, ⟪wv u i j, y⟫_ℝ ^ 2 = ((n : ℝ)⁻¹ ^ 2 / 2) * (⟪y, u i⟫_ℝ - ⟪y, u j⟫_ℝ) ^ 2 := by
    intro i j
    rw [wv, inner_smul_left, RCLike.conj_to_real, inner_sub_left, real_inner_comm (u i),
      real_inner_comm (u j), mul_pow, div_pow, hs]
  simp_rw [e, ← Finset.mul_sum]
  rw [sum_sq_diff, inner_smul_right, inner_sum]
  field_simp

/-- `t ⬝ᵥ Ŝ t` in terms of the synthesized vector. -/
noncomputable def Shat {k : ℕ} (v : Fin k → H) (n : ℕ) (u : Fin n → H) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b => (n : ℝ)⁻¹ * ∑ i, ⟪v a, u i⟫_ℝ * ⟪v b, u i⟫_ℝ -
    ⟪v a, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ * ⟪v b, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ

noncomputable def Smat {k : ℕ} (v : Fin k → H) (Sig : H →L[ℝ] H) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun a b => ⟪v a, Sig (v b)⟫_ℝ

/-- A rank-one-sum quadratic form: `Σ_ab t_a t_b (Σ_i q_ai q_bi) = Σ_i (Σ_a t_a q_ai)²`. -/
lemma quad_rank {k m : ℕ} (t : Fin k → ℝ) (q : Fin k → Fin m → ℝ) :
    ∑ a, t a * ∑ b, (∑ i, q a i * q b i) * t b = ∑ i, (∑ a, t a * q a i) ^ 2 := by
  calc ∑ a, t a * ∑ b, (∑ i, q a i * q b i) * t b
      = ∑ a, ∑ b, ∑ i, t a * q a i * (t b * q b i) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ a, ∑ i, ∑ b, t a * q a i * (t b * q b i) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ i, ∑ a, ∑ b, t a * q a i * (t b * q b i) := Finset.sum_comm
    _ = ∑ i, (∑ a, t a * q a i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, Finset.sum_mul_sum]

lemma bil {k : ℕ} (t : Fin k → ℝ) (X Y : Fin k → Fin k → ℝ) (c : ℝ) :
    ∑ a, t a * ∑ b, (c * X a b - Y a b) * t b =
      c * ∑ a, t a * ∑ b, X a b * t b - ∑ a, t a * ∑ b, Y a b * t b := by
  have h1 : ∀ a, t a * ∑ b, (c * X a b - Y a b) * t b =
      c * (t a * ∑ b, X a b * t b) - t a * ∑ b, Y a b * t b := by
    intro a
    have : ∑ b, (c * X a b - Y a b) * t b = c * ∑ b, X a b * t b - ∑ b, Y a b * t b := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [this]; ring
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_sub_distrib, ← Finset.mul_sum]

lemma Q2 {k n : ℕ} (v : Fin k → H) (u : Fin n → H) (t : Fin k → ℝ) :
    t ⬝ᵥ (Shat v n u *ᵥ t) =
      (n : ℝ)⁻¹ * ∑ i, ⟪embf v t, u i⟫_ℝ ^ 2 - ⟪embf v t, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ ^ 2 := by
  have e1 : t ⬝ᵥ (Shat v n u *ᵥ t) = ∑ a, t a * ∑ b, ((n : ℝ)⁻¹ * ∑ i, ⟪v a, u i⟫_ℝ * ⟪v b, u i⟫_ℝ -
      ⟪v a, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ * ⟪v b, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ) * t b := by
    simp [dotProduct, Matrix.mulVec, Shat]
  rw [e1]
  have hb := bil t (fun a b => ∑ i, ⟪v a, u i⟫_ℝ * ⟪v b, u i⟫_ℝ)
      (fun a b => ∑ _i : Fin 1, ⟪v a, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ * ⟪v b, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ)
      ((n : ℝ)⁻¹)
  have hq2 := quad_rank t (fun a (_ : Fin 1) => ⟪v a, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ)
  simp only [Finset.univ_unique, Finset.sum_singleton] at hb hq2
  rw [hb, quad_rank t (fun a i => ⟪v a, u i⟫_ℝ), hq2]
  simp only [inner_embf]

lemma Shat_quad {k n : ℕ} (hn : 1 ≤ n) (v : Fin k → H) (u : Fin n → H) (t : Fin k → ℝ) :
    t ⬝ᵥ (Shat v n u *ᵥ t) = ∑ i, ∑ j, ⟪wv u i j, embf v t⟫_ℝ ^ 2 := by
  rw [Q2, Q1 hn]

lemma Shat_psd {k n : ℕ} (hn : 1 ≤ n) (v : Fin k → H) (u : Fin n → H) :
    (Shat v n u).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, Shat, Matrix.of_apply, star_trivial]
    rw [Finset.sum_congr rfl fun i _ => mul_comm ⟪v b, u i⟫_ℝ ⟪v a, u i⟫_ℝ, mul_comm (⟪v b, _⟫_ℝ)]
  · rw [star_trivial, Shat_quad hn]; positivity

lemma Smat_quad {k : ℕ} (v : Fin k → H) (Sig : H →L[ℝ] H) (t : Fin k → ℝ) :
    t ⬝ᵥ (Smat v Sig *ᵥ t) = ⟪embf v t, Sig (embf v t)⟫_ℝ := by
  simp only [dotProduct, Matrix.mulVec, Smat, Matrix.of_apply, embf, map_sum, map_smul,
    inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma Smat_psd {k : ℕ} (v : Fin k → H) (Sig : H →L[ℝ] H)
    (hsym : ∀ x y : H, ⟪Sig x, y⟫_ℝ = ⟪x, Sig y⟫_ℝ) (hpos : ∀ x : H, 0 ≤ ⟪x, Sig x⟫_ℝ) :
    (Smat v Sig).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, Smat, Matrix.of_apply, star_trivial]
    rw [← hsym, real_inner_comm]
  · rw [star_trivial, Smat_quad]; exact hpos _

end Boot

end UniformKIV.PB1

namespace UniformKIV.PB1

open Complex

section Laws

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

lemma cPG_cont {n k : ℕ} (v : Fin k → H) :
    Continuous fun p : (Fin n → H) × (Fin n → Fin n → ℝ) => cP v (Gb p.1 p.2) :=
  (cP v).continuous.comp Gb_cont

lemma charFun_lin {n : ℕ} (c : Fin n → Fin n → ℝ) :
    ∫ h, cexp (↑(lin c h) * I) ∂(multLaw n) = cexp (-(↑(∑ i, ∑ j, c i j ^ 2 : ℝ) / 2)) := by
  have e : ∫ h, cexp (↑(lin c h) * I) ∂(multLaw n) = charFun ((multLaw n).map (lin c)) 1 := by
    rw [charFun_apply_real, integral_map (lin_cont c).measurable.aemeasurable (by fun_prop)]
    simp
  rw [e, lin_law, charFun_gaussianReal]
  congr 1
  rw [show ((sq2 c : ℝ) : ℂ) = ((∑ i, ∑ j, c i j ^ 2 : ℝ) : ℂ) from rfl]
  push_cast; ring

lemma lawX {n k : ℕ} (hn : 1 ≤ n) (v : Fin k → H) (u : Fin n → H) :
    (multLaw n).map (fun h => cP v (Gb u h)) = multivariateGaussian 0 (Shat v n u) := by
  have hmeas : Measurable fun h => cP v (Gb u h) :=
    ((cPG_cont v).comp (Continuous.prodMk continuous_const continuous_id)).measurable
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_multivariateGaussian (Shat_psd hn v u), charFun_apply,
    integral_map hmeas.aemeasurable (by fun_prop)]
  have e : ∀ h, ⟪cP v (Gb u h), t⟫_ℝ = lin (fun i j => ⟪wv u i j, embf v t⟫_ℝ) h := by
    intro h; rw [inner_cP, real_inner_comm, Gb_eq, inner_bsum]
  simp_rw [e]
  rw [charFun_lin, ← Shat_quad hn v u]
  simp

lemma lawZ {k : ℕ} (v : Fin k → H) (Sig : H →L[ℝ] H)
    (hsym : ∀ x y : H, ⟪Sig x, y⟫_ℝ = ⟪x, Sig y⟫_ℝ) (hpos : ∀ x : H, 0 ≤ ⟪x, Sig x⟫_ℝ)
    (ν : Measure H) (hν : IsGaussianWithCov ν Sig) :
    ν.map (cP v) = multivariateGaussian 0 (Smat v Sig) := by
  haveI := hν.1
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_multivariateGaussian (Smat_psd v Sig hsym hpos), charFun_apply,
    integral_map (cP v).continuous.measurable.aemeasurable (by fun_prop)]
  have e : ∀ z, ⟪cP v z, t⟫_ℝ = ⟪z, embf v t⟫_ℝ := by
    intro z; rw [inner_cP, real_inner_comm]
  simp_rw [e]
  have hm : Measurable fun z : H => ⟪z, embf v t⟫_ℝ := by fun_prop
  have e2 : ∫ z, cexp (↑⟪z, embf v t⟫_ℝ * I) ∂ν =
      charFun (ν.map fun z : H => ⟪z, embf v t⟫_ℝ) 1 := by
    rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    simp
  rw [e2, hν.2, charFun_gaussianReal, Real.coe_toNNReal _ (hpos _), ← Smat_quad]
  simp

/-- Hölder continuity of the matrix square root transfers continuity of the data to the root. -/
lemma sqrt_cont {X : Type*} [TopologicalSpace X] {k : ℕ} (f : X → Matrix (Fin k) (Fin k) ℝ)
    (hf : ∀ a b, Continuous fun x => f x a b) (hpsd : ∀ x, (f x).PosSemidef) (a b : Fin k) :
    Continuous fun x => CFC.sqrt (f x) a b := by
  rw [continuous_iff_continuousAt]
  intro x0
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  obtain ⟨D, hD⟩ : ∃ D : X → ℝ, D = fun x => ∑ i, ∑ j, (f x i j - f x0 i j) ^ 2 := ⟨_, rfl⟩
  have hDc : Continuous D := by rw [hD]; fun_prop
  have hD0 : D x0 = 0 := by rw [hD]; simp
  have hg : Continuous fun x => Real.sqrt (Real.sqrt (Fintype.card (Fin k)) * Real.sqrt (D x)) := by
    fun_prop
  have hlim : Filter.Tendsto (fun x => Real.sqrt (Real.sqrt (Fintype.card (Fin k)) *
      Real.sqrt (D x))) (nhds x0) (nhds 0) := by
    have := hg.tendsto x0
    simpa [hD0] using this
  refine squeeze_zero (fun x => dist_nonneg) (fun x => ?_) hlim
  rw [Real.dist_eq]
  apply Real.abs_le_sqrt
  have hps := powers_stormer (f x) (f x0) (hpsd x) (hpsd x0)
  have hDx : D x = ∑ i, ∑ j, (f x i j - f x0 i j) ^ 2 := by rw [hD]
  rw [hDx]
  refine le_trans ?_ hps
  have h1 : (CFC.sqrt (f x) a b - CFC.sqrt (f x0) a b) ^ 2 ≤
      ∑ j, (CFC.sqrt (f x) a j - CFC.sqrt (f x0) a j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (CFC.sqrt (f x) a j - CFC.sqrt (f x0) a j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ b)
  refine h1.trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, (CFC.sqrt (f x) i j - CFC.sqrt (f x0) i j) ^ 2)
    (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ a)

lemma Shat_entry_cont {n k : ℕ} (v : Fin k → H) (a b : Fin k) :
    Continuous fun u : Fin n → H => Shat v n u a b := by
  simp only [Shat, Matrix.of_apply]; fun_prop

/-- The coupling map `ξ ↦ (Ŝ(u)^{1/2} ξ, S^{1/2} ξ)`. -/
noncomputable def Fc {n k : ℕ} (v : Fin k → H) (Sig : H →L[ℝ] H)
    (p : (Fin n → H) × EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) :=
  (WithLp.toLp 2 (CFC.sqrt (Shat v n p.1) *ᵥ WithLp.ofLp p.2),
    WithLp.toLp 2 (CFC.sqrt (Smat v Sig) *ᵥ WithLp.ofLp p.2))

lemma Fc_cont {n k : ℕ} (hn : 1 ≤ n) (v : Fin k → H) (Sig : H →L[ℝ] H) :
    Continuous (Fc (n := n) v Sig) := by
  have hs : ∀ a b, Continuous fun u : Fin n → H => CFC.sqrt (Shat v n u) a b :=
    sqrt_cont (fun u => Shat v n u) (fun a b => Shat_entry_cont v a b) (fun u => Shat_psd hn v u)
  unfold Fc
  refine Continuous.prodMk ?_ ?_
  · refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun a => ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finset_sum _ fun b _ => ?_
    exact ((hs a b).comp continuous_fst).mul
      ((continuous_apply b).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  · refine (PiLp.continuous_toLp 2 _).comp ?_
    refine continuous_pi fun a => ?_
    simp only [Matrix.mulVec, dotProduct]
    refine continuous_finset_sum _ fun b _ => ?_
    exact continuous_const.mul
      ((continuous_apply b).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

/-- The parametric Gaussian coupling of the projected laws. -/
noncomputable def gam {n k : ℕ} (hn : 1 ≤ n) (v : Fin k → H) (Sig : H →L[ℝ] H) :
    Kernel (Fin n → H) (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k)) :=
  (Kernel.deterministic id measurable_id ×ₖ
    Kernel.const (Fin n → H) (stdGaussian (EuclideanSpace ℝ (Fin k)))).map (Fc v Sig)

instance gam_markov {n k : ℕ} (hn : 1 ≤ n) (v : Fin k → H) (Sig : H →L[ℝ] H) :
    IsMarkovKernel (gam hn v Sig) := by
  unfold gam
  exact Kernel.IsMarkovKernel.map _ (Fc_cont hn v Sig).measurable

lemma gam_apply {n k : ℕ} (hn : 1 ≤ n) (v : Fin k → H) (Sig : H →L[ℝ] H) (u : Fin n → H) :
    gam hn v Sig u = (stdGaussian (EuclideanSpace ℝ (Fin k))).map (fun ξ => Fc v Sig (u, ξ)) := by
  unfold gam
  rw [Kernel.map_apply _ (Fc_cont hn v Sig).measurable, Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (Fc_cont hn v Sig).measurable measurable_prodMk_left]
  rfl

lemma mvG_eq {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) :
    multivariateGaussian 0 S = (stdGaussian (EuclideanSpace ℝ (Fin k))).map
      (fun ξ => WithLp.toLp 2 (CFC.sqrt S *ᵥ WithLp.ofLp ξ)) := by
  unfold multivariateGaussian
  congr 1
  funext ξ
  rw [zero_add]
  rfl

lemma gam_fst {n k : ℕ} (hn : 1 ≤ n) (v : Fin k → H) (Sig : H →L[ℝ] H) (u : Fin n → H) :
    (gam hn v Sig u).map Prod.fst = (multLaw n).map (fun h => cP v (Gb u h)) := by
  have hFm : Measurable fun ξ : EuclideanSpace ℝ (Fin k) => Fc v Sig (u, ξ) :=
    ((Fc_cont hn v Sig).comp (Continuous.prodMk continuous_const continuous_id)).measurable
  rw [lawX hn v u, gam_apply, Measure.map_map measurable_fst hFm, mvG_eq]
  rfl

lemma gam_snd {n k : ℕ} (hn : 1 ≤ n) (v : Fin k → H) (Sig : H →L[ℝ] H)
    (hsym : ∀ x y : H, ⟪Sig x, y⟫_ℝ = ⟪x, Sig y⟫_ℝ) (hpos : ∀ x : H, 0 ≤ ⟪x, Sig x⟫_ℝ)
    (ν : Measure H) (hν : IsGaussianWithCov ν Sig) (u : Fin n → H) :
    (gam hn v Sig u).map Prod.snd = ν.map (cP v) := by
  have hFm : Measurable fun ξ : EuclideanSpace ℝ (Fin k) => Fc v Sig (u, ξ) :=
    ((Fc_cont hn v Sig).comp (Continuous.prodMk continuous_const continuous_id)).measurable
  rw [lawZ v Sig hsym hpos ν hν, gam_apply, Measure.map_map measurable_snd hFm, mvG_eq]
  rfl

end Laws

end UniformKIV.PB1

namespace UniformKIV.PB1

section Std

variable {k : ℕ}

local notation "Ek" => EuclideanSpace ℝ (Fin k)

lemma std_inner_law (y : Ek) :
    (stdGaussian Ek).map (fun ξ => ⟪y, ξ⟫_ℝ) = gaussianReal 0 (‖y‖ ^ 2).toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian Ek) (innerSL ℝ y)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  have e : (fun ξ : Ek => ⟪y, ξ⟫_ℝ) = ⇑(innerSL ℝ y) := by funext ξ; simp
  rw [e, h]

/-- Matrix action written through coordinates. -/
noncomputable def mv (M : Matrix (Fin k) (Fin k) ℝ) (ξ : Ek) : Ek :=
  WithLp.toLp 2 (M *ᵥ WithLp.ofLp ξ)

lemma mv_apply (M : Matrix (Fin k) (Fin k) ℝ) (ξ : Ek) (a : Fin k) :
    mv M ξ a = ∑ b, M a b * ξ b := rfl

lemma inner_mv (M : Matrix (Fin k) (Fin k) ℝ) (ξ w : Ek) :
    ⟪mv M ξ, w⟫_ℝ = ⟪mv Mᵀ w, ξ⟫_ℝ := by
  simp only [PiLp.inner_apply, mv_apply, Matrix.transpose_apply, RCLike.inner_apply,
    conj_trivial, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma norm_sq_eq_sum (x : Ek) : ‖x‖ ^ 2 = ∑ a, x a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

lemma norm_mv_le (M : Matrix (Fin k) (Fin k) ℝ) (ξ : Ek) :
    ‖mv M ξ‖ ^ 2 ≤ (∑ a, ∑ b, M a b ^ 2) * ‖ξ‖ ^ 2 := by
  rw [norm_sq_eq_sum, norm_sq_eq_sum ξ, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [mv_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma mv_cont (M : Matrix (Fin k) (Fin k) ℝ) : Continuous (mv M) := by
  unfold mv
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun a => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finset_sum _ fun b _ => ?_
  exact continuous_const.mul ((continuous_apply b).comp (PiLp.continuous_ofLp 2 _))

/-- `mv` as a continuous linear map. -/
noncomputable def mvL (M : Matrix (Fin k) (Fin k) ℝ) : Ek →L[ℝ] Ek :=
  { toFun := mv M
    map_add' := fun x y => by
      unfold mv; rw [WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]
    map_smul' := fun c x => by
      unfold mv; rw [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul]; rfl
    cont := mv_cont M }

lemma mvL_apply (M : Matrix (Fin k) (Fin k) ℝ) (ξ : Ek) : mvL M ξ = mv M ξ := rfl

lemma std_sq_mv (M : Matrix (Fin k) (Fin k) ℝ) :
    ∫ ξ, ‖mv M ξ‖ ^ 2 ∂(stdGaussian Ek) = ∑ a, ∑ b, M a b ^ 2 := by
  have hrow : ∀ a, ∀ ξ : Ek, mv M ξ a = ⟪WithLp.toLp 2 (fun b => M a b), ξ⟫_ℝ := by
    intro a ξ
    simp only [mv_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [mul_comm]
  have hint : ∀ a, Integrable (fun ξ : Ek => ⟪WithLp.toLp 2 (fun b => M a b), ξ⟫_ℝ ^ 2)
      (stdGaussian Ek) := by
    intro a
    have := integrable_sq_gaussianReal ((‖WithLp.toLp 2 (fun b => M a b)‖ ^ 2).toNNReal)
    rw [← std_inner_law] at this
    exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
      (by fun_prop)).1 this
  simp_rw [norm_sq_eq_sum, hrow]
  rw [integral_finset_sum _ fun a _ => hint a]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : ∫ ξ, ⟪WithLp.toLp 2 (fun b => M a b), ξ⟫_ℝ ^ 2 ∂(stdGaussian Ek) =
      ∫ x, x ^ 2 ∂((stdGaussian Ek).map fun ξ => ⟪WithLp.toLp 2 (fun b => M a b), ξ⟫_ℝ) :=
    (integral_map (by fun_prop) (continuous_pow 2).aestronglyMeasurable).symm
  rw [e, std_inner_law, integral_sq_gaussianReal, Real.coe_toNNReal _ (by positivity),
    norm_sq_eq_sum]

/-- Gaussian tail for `M ξ` with a Frobenius-norm budget. -/
lemma tail_E1 (M : Matrix (Fin k) (Fin k) ℝ) (s : ℝ) (hs : 0 ≤ s)
    (hM : ∑ a, ∑ b, M a b ^ 2 ≤ s ^ 2) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ((stdGaussian Ek) {ξ | (3 + Real.sqrt (2 * Real.log (1 / η))) * s < ‖mv M ξ‖}).toReal ≤ η := by
  have hMm := (mv_cont M).measurable
  obtain ⟨C1, hC1⟩ : ∃ C1 : Ek →L[ℝ] Ek, C1 = mvL M ∘L mvL Mᵀ := ⟨_, rfl⟩
  have hg : IsGaussianWithCov ((stdGaussian Ek).map (mv M)) C1 := by
    refine ⟨Measure.isProbabilityMeasure_map hMm.aemeasurable, fun w => ?_⟩
    rw [Measure.map_map (by fun_prop) hMm]
    have e : ((fun x : Ek => ⟪x, w⟫_ℝ) ∘ mv M) = fun ξ => ⟪mv Mᵀ w, ξ⟫_ℝ := by
      funext ξ; exact inner_mv M ξ w
    rw [e, std_inner_law]
    congr 2
    rw [hC1, ContinuousLinearMap.comp_apply, mvL_apply, mvL_apply,
      real_inner_comm (mv M (mv Mᵀ w)) w, inner_mv, real_inner_self_eq_norm_sq]
  have hC : ∀ w : Ek, ⟪w, C1 w⟫_ℝ ≤ s ^ 2 * ‖w‖ ^ 2 := by
    intro w
    rw [hC1, ContinuousLinearMap.comp_apply, mvL_apply, mvL_apply,
      real_inner_comm (mv M (mv Mᵀ w)) w, inner_mv, real_inner_self_eq_norm_sq]
    have h1 := norm_mv_le Mᵀ w
    have h2 : ∑ a, ∑ b, Mᵀ a b ^ 2 = ∑ a, ∑ b, M a b ^ 2 := by
      simp only [Matrix.transpose_apply]; exact Finset.sum_comm
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hM (by positivity))
  have hτ : ∫ z, ‖z‖ ^ 2 ∂((stdGaussian Ek).map (mv M)) ≤ s ^ 2 := by
    rw [integral_map (f := fun z : Ek => ‖z‖ ^ 2) hMm.aemeasurable (by fun_prop), std_sq_mv]
    exact hM
  have ht := gaussian_norm_upper_tail ((stdGaussian Ek).map (mv M)) C1 hg s (s ^ 2) hs hC hτ η hη0 hη1
  rw [Real.sqrt_sq hs] at ht
  rw [Measure.map_apply hMm (measurableSet_lt measurable_const continuous_norm.measurable)] at ht
  convert ht using 4
  ext ξ
  simp only [Set.mem_setOf_eq, Set.mem_preimage]
  constructor <;> intro h <;> linarith

end Std

section Res

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The residual of the projection onto `span v`, as a continuous linear map. -/
noncomputable def resL {k : ℕ} (v : Fin k → H) : H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - ∑ a, (innerSL ℝ (v a)).smulRight (v a)

lemma resL_apply {k : ℕ} (v : Fin k → H) (x : H) : resL v x = x - ∑ a, ⟪v a, x⟫_ℝ • v a := by
  simp [resL]

lemma resL_symm {k : ℕ} (v : Fin k → H) (x y : H) : ⟪resL v x, y⟫_ℝ = ⟪x, resL v y⟫_ℝ := by
  simp only [resL_apply, inner_sub_left, inner_sub_right, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm x (v j)]; ring

lemma resL_norm_le {k : ℕ} {v : Fin k → H} (hv : Orthonormal ℝ v) (x : H) :
    ‖resL v x‖ ≤ (1 + k) * ‖x‖ := by
  rw [resL_apply]
  have hs : ‖∑ j, ⟪v j, x⟫_ℝ • v j‖ ≤ k * ‖x‖ := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j ∈ Finset.univ, ‖⟪v j, x⟫_ℝ • v j‖ ≤ ‖x‖ := fun j _ => by
      rw [norm_smul, hv.1 j, mul_one, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (by rw [hv.1 j, one_mul])
    refine (Finset.sum_le_sum this).trans ?_
    simp
  calc ‖x - ∑ j, ⟪v j, x⟫_ℝ • v j‖ ≤ ‖x‖ + ‖∑ j, ⟪v j, x⟫_ℝ • v j‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + k * ‖x‖ := by linarith
    _ = (1 + k) * ‖x‖ := by ring

lemma decomp {k : ℕ} (v : Fin k → H) (x : H) : x = embf v (cP v x) + resL v x := by
  rw [embf_cP, resL_apply]; abel

lemma embf_sub {k : ℕ} (v : Fin k → H) (s t : EuclideanSpace ℝ (Fin k)) :
    embf v (s - t) = embf v s - embf v t := by
  simp only [embf, WithLp.ofLp_sub, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- `Σ_{ij} ‖ρ_i - ρ_j‖² ≤ 2 n Σ ‖ρ_i‖²`. -/
lemma sum_norm_sq_diff_le {n : ℕ} (ρ : Fin n → H) :
    ∑ i, ∑ j, ‖ρ i - ρ j‖ ^ 2 ≤ 2 * n * ∑ i, ‖ρ i‖ ^ 2 := by
  have e : ∀ i, ∑ j, ‖ρ i - ρ j‖ ^ 2 = n * ‖ρ i‖ ^ 2 + ∑ j, ‖ρ j‖ ^ 2 - 2 * ⟪ρ i, ∑ j, ρ j⟫_ℝ := by
    intro i
    have : ∀ j, ‖ρ i - ρ j‖ ^ 2 = ‖ρ i‖ ^ 2 + ‖ρ j‖ ^ 2 - 2 * ⟪ρ i, ρ j⟫_ℝ := fun j => by
      rw [norm_sub_sq_real]; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inner_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.mul_sum, ← sum_inner, real_inner_self_eq_norm_sq]
  have : 0 ≤ ‖∑ j, ρ j‖ ^ 2 := by positivity
  linarith

end Res

end UniformKIV.PB1

namespace UniformKIV.PB1

section Tails2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

lemma isGaussian_of_cov' {ν : Measure H} {C : H →L[ℝ] H} (hν : IsGaussianWithCov ν C) :
    IsGaussian ν := by
  haveI := hν.1
  refine isGaussian_of_map_eq_gaussianReal fun L => ?_
  obtain ⟨h, hh⟩ : ∃ h, h = (InnerProductSpace.toDual ℝ H).symm L := ⟨_, rfl⟩
  refine ⟨0, (⟪h, C h⟫_ℝ).toNNReal, ?_⟩
  have e : (⇑L) = fun x => ⟪x, h⟫_ℝ := by
    funext x
    rw [hh, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  rw [e]
  exact hν.2 h

/-- Monotonicity of the tail event in the threshold. -/
lemma tail_mono {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (a b : ℝ) (hab : a ≤ b) :
    (μ {x | b < f x}).toReal ≤ (μ {x | a < f x}).toReal := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx => ?_)
  simp only [Set.mem_setOf_eq] at hx ⊢
  linarith

lemma thr_mono (η a b : ℝ) (hη0 : 0 < η) (hη1 : η < 1) (hab : a ≤ b) (ha : 0 ≤ a) :
    (3 + Real.sqrt (2 * Real.log (1 / η))) * Real.sqrt a ≤
      (3 + Real.sqrt (2 * Real.log (1 / η))) * Real.sqrt b :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) (by positivity)

/-- The bootstrap residual tail (event `E2`). -/
lemma tail_E2 {n k : ℕ} (hn : 1 ≤ n) (v : Fin k → H) (u : Fin n → H)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ((multLaw n) {h | (3 + Real.sqrt (2 * Real.log (1 / η))) *
        Real.sqrt ((n : ℝ)⁻¹ * ∑ i, ‖u i - ∑ a, ⟪v a, u i⟫_ℝ • v a‖ ^ 2) <
        ‖resL v (Gb u h)‖}).toReal ≤ η := by
  obtain ⟨r, hr⟩ : ∃ r : Fin n → Fin n → H, r = fun i j => resL v (wv u i j) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : (Fin n → Fin n → ℝ) → H, F = fun h => ∑ i, ∑ j, h i j • r i j :=
    ⟨_, rfl⟩
  have hFG : ∀ h, resL v (Gb u h) = F h := by
    intro h
    rw [hF, hr, Gb_eq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
  have hFc : Continuous F := by rw [hF]; fun_prop
  have hFm := hFc.measurable
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ i, ∑ j, ‖r i j‖ ^ 2 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨C2, hC2⟩ : ∃ C2 : H →L[ℝ] H,
      C2 = ∑ i, ∑ j, (innerSL ℝ (r i j)).smulRight (r i j) := ⟨_, rfl⟩
  have hC2w : ∀ w, ⟪w, C2 w⟫_ℝ = ∑ i, ∑ j, ⟪r i j, w⟫_ℝ ^ 2 := by
    intro w
    rw [hC2]
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm w (r i j)]; ring
  have hg : IsGaussianWithCov ((multLaw n).map F) C2 := by
    refine ⟨Measure.isProbabilityMeasure_map hFm.aemeasurable, fun w => ?_⟩
    rw [Measure.map_map (by fun_prop) hFm]
    have e : ((fun x : H => ⟪x, w⟫_ℝ) ∘ F) = lin (fun i j => ⟪r i j, w⟫_ℝ) := by
      funext h; simp only [Function.comp_apply, hF]; exact inner_bsum r h w
    rw [e, lin_law]
    congr 1
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by rw [hC2w]; positivity), hC2w]
    rfl
  have hC : ∀ w : H, ⟪w, C2 w⟫_ℝ ≤ (Real.sqrt T) ^ 2 * ‖w‖ ^ 2 := by
    intro w
    rw [hC2w, Real.sq_sqrt hT0, hT, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_pow]
    have := abs_real_inner_le_norm (r i j) w
    have h0 : 0 ≤ |⟪r i j, w⟫_ℝ| := abs_nonneg _
    calc ⟪r i j, w⟫_ℝ ^ 2 = |⟪r i j, w⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖r i j‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ h0 this 2
  have hτ : ∫ z, ‖z‖ ^ 2 ∂((multLaw n).map F) ≤ T := by
    rw [integral_map (f := fun z : H => ‖z‖ ^ 2) hFm.aemeasurable (by fun_prop), hF,
      bsum_sq_integral, hT]
  have ht := gaussian_norm_upper_tail ((multLaw n).map F) C2 hg (Real.sqrt T) T
    (Real.sqrt_nonneg _) hC hτ η hη0 hη1
  rw [Measure.map_apply hFm (measurableSet_lt measurable_const continuous_norm.measurable)] at ht
  -- compare `T` with the empirical residual
  have hTle : T ≤ (n : ℝ)⁻¹ * ∑ i, ‖u i - ∑ a, ⟪v a, u i⟫_ℝ • v a‖ ^ 2 := by
    have hrw : ∀ i j, r i j = ((n : ℝ)⁻¹ / Real.sqrt 2) • (resL v (u i) - resL v (u j)) := by
      intro i j; rw [hr]; simp only [wv, map_smul, map_sub]
    have hsq : ((n : ℝ)⁻¹ / Real.sqrt 2) ^ 2 = (n : ℝ)⁻¹ ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
    have e1 : T = (n : ℝ)⁻¹ ^ 2 / 2 * ∑ i, ∑ j, ‖resL v (u i) - resL v (u j)‖ ^ 2 := by
      rw [hT, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hrw, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hsq]
    have e2 : ∀ i, u i - ∑ a, ⟪v a, u i⟫_ℝ • v a = resL v (u i) := fun i => (resL_apply v _).symm
    simp_rw [e2]
    rw [e1]
    have hb := sum_norm_sq_diff_le (fun i => resL v (u i))
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hc : 0 ≤ (n : ℝ)⁻¹ ^ 2 / 2 := by positivity
    have := mul_le_mul_of_nonneg_left hb hc
    have e3 : (n : ℝ)⁻¹ ^ 2 / 2 * (2 * n * ∑ i, ‖resL v (u i)‖ ^ 2) =
        (n : ℝ)⁻¹ * ∑ i, ‖resL v (u i)‖ ^ 2 := by
      field_simp
    linarith
  refine (tail_mono (multLaw n) (fun h => ‖resL v (Gb u h)‖) _ _
    (thr_mono η T _ hη0 hη1 hTle hT0)).trans ?_
  have hset : {h : Fin n → Fin n → ℝ | (3 + Real.sqrt (2 * Real.log (1 / η))) * Real.sqrt T <
      ‖resL v (Gb u h)‖} = F ⁻¹' {a | Real.sqrt T + (2 + Real.sqrt (2 * Real.log (1 / η))) *
      Real.sqrt T < ‖a‖} := by
    ext h
    simp only [Set.mem_setOf_eq, Set.mem_preimage, hFG]
    constructor <;> intro hh <;> linarith
  rw [hset]
  exact ht

/-- The population residual tail (event `E3`). -/
lemma tail_E3 {k : ℕ} (v : Fin k → H) (Sig : H →L[ℝ] H)
    (hpos : ∀ x : H, 0 ≤ ⟪x, Sig x⟫_ℝ)
    (ν : Measure H) (hν : IsGaussianWithCov ν Sig)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    (ν {z | (3 + Real.sqrt (2 * Real.log (1 / η))) *
        Real.sqrt (∫ z, ‖z - ∑ a, ⟪v a, z⟫_ℝ • v a‖ ^ 2 ∂ν) < ‖resL v z‖}).toReal ≤ η := by
  haveI := hν.1
  haveI : IsGaussian ν := isGaussian_of_cov' hν
  have hint2 : Integrable (fun z : H => ‖z‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 IsGaussian.memLp_two_id
  have hRm := (resL v).continuous.measurable
  obtain ⟨t2, ht2⟩ : ∃ t2 : ℝ, t2 = ∫ z, ‖resL v z‖ ^ 2 ∂ν := ⟨_, rfl⟩
  have ht2' : ∫ z, ‖z - ∑ a, ⟪v a, z⟫_ℝ • v a‖ ^ 2 ∂ν = t2 := by
    rw [ht2]; simp_rw [resL_apply]
  rw [ht2']
  have ht20 : 0 ≤ t2 := by rw [ht2]; exact integral_nonneg fun _ => by positivity
  have hintR : Integrable (fun z : H => ‖resL v z‖ ^ 2) ν := by
    refine (hint2.const_mul (‖resL v‖ ^ 2)).mono' (by fun_prop) (Filter.Eventually.of_forall
      fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((resL v).le_opNorm z) 2
  obtain ⟨C3, hC3⟩ : ∃ C3 : H →L[ℝ] H, C3 = resL v ∘L Sig ∘L resL v := ⟨_, rfl⟩
  have hC3w : ∀ w, ⟪w, C3 w⟫_ℝ = ⟪resL v w, Sig (resL v w)⟫_ℝ := by
    intro w
    rw [hC3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← resL_symm]
  have hg : IsGaussianWithCov (ν.map (resL v)) C3 := by
    refine ⟨Measure.isProbabilityMeasure_map hRm.aemeasurable, fun w => ?_⟩
    rw [Measure.map_map (by fun_prop) hRm]
    have e : ((fun x : H => ⟪x, w⟫_ℝ) ∘ resL v) = fun x => ⟪x, resL v w⟫_ℝ := by
      funext x; exact resL_symm v x w
    rw [e, hν.2, hC3w]
  -- second moments
  have hmom : ∀ x : H, ⟪x, Sig x⟫_ℝ = ∫ z, ⟪z, x⟫_ℝ ^ 2 ∂ν := by
    intro x
    have hm : Measurable fun z : H => ⟪z, x⟫_ℝ := by fun_prop
    rw [← integral_map (f := fun y : ℝ => y ^ 2) hm.aemeasurable (by fun_prop), hν.2,
      integral_sq_gaussianReal, Real.coe_toNNReal _ (hpos x)]
  have hC : ∀ w : H, ⟪w, C3 w⟫_ℝ ≤ (Real.sqrt t2) ^ 2 * ‖w‖ ^ 2 := by
    intro w
    rw [hC3w, hmom, Real.sq_sqrt ht20, ht2, ← integral_mul_const]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => by positivity)
      (hintR.mul_const _) (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [← resL_symm, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hτ : ∫ z, ‖z‖ ^ 2 ∂(ν.map (resL v)) ≤ t2 := by
    rw [integral_map (f := fun z : H => ‖z‖ ^ 2) hRm.aemeasurable (by fun_prop), ht2]
  have ht := gaussian_norm_upper_tail (ν.map (resL v)) C3 hg (Real.sqrt t2) t2
    (Real.sqrt_nonneg _) hC hτ η hη0 hη1
  rw [Measure.map_apply hRm (measurableSet_lt measurable_const continuous_norm.measurable)] at ht
  convert ht using 4
  ext z
  simp only [Set.mem_setOf_eq, Set.mem_preimage]
  constructor <;> intro hh <;> linarith

end Tails2

end UniformKIV.PB1

namespace UniformKIV.PB1

section Main

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]

lemma three_split (c x y z w : ℝ) (hc : 0 ≤ c) (h : c * (x + y + z) < w) (a b d : ℝ)
    (hw : w ≤ a + b + d) : c * x < a ∨ c * y < b ∨ c * z < d := by
  by_contra hh
  push_neg at hh
  obtain ⟨h1, h2, h3⟩ := hh
  nlinarith

lemma k_quarter (k : ℕ) : ((k : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k), Real.sqrt_eq_rpow]
  norm_num

lemma cPGu_cont {n k : ℕ} (v : Fin k → H) (u : Fin n → H) :
    Continuous fun h : Fin n → Fin n → ℝ => cP v (Gb u h) := by
  unfold Gb; fun_prop

lemma pair_meas {n k : ℕ} (v : Fin k → H) (u : Fin n → H) :
    Measurable fun p : (Fin n → Fin n → ℝ) × H => (cP v (Gb u p.1), cP v p.2) :=
  (((cPGu_cont v u).comp continuous_fst).prodMk ((cP v).continuous.comp continuous_snd)).measurable

set_option maxHeartbeats 1600000 in
lemma bootstrap_abstract_bound_main
    (Sig : H →L[ℝ] H) (hsym : ∀ x y : H, ⟪Sig x, y⟫_ℝ = ⟪x, Sig y⟫_ℝ)
    (hpos : ∀ x : H, 0 ≤ ⟪x, Sig x⟫_ℝ) (ν : Measure H) (hν : IsGaussianWithCov ν Sig)
    (n k : ℕ) (hn : 1 ≤ n) (v : Fin k → H) (hv : Orthonormal ℝ v)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ κ : Kernel (Fin n → H) ((Fin n → Fin n → ℝ) × H), IsMarkovKernel κ ∧
      (∀ u, (κ u).map Prod.fst = multLaw n) ∧ (∀ u, (κ u).map Prod.snd = ν) ∧
      ∀ u : Fin n → H,
        (κ u {q | (3 + Real.sqrt (2 * Real.log (1 / η))) *
            ((k : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.sqrt (∑ a, ∑ b,
                ((n : ℝ)⁻¹ * ∑ i, ⟪v a, u i⟫_ℝ * ⟪v b, u i⟫_ℝ -
                  ⟪v a, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ * ⟪v b, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ -
                  ⟪v a, Sig (v b)⟫_ℝ) ^ 2)) +
              Real.sqrt ((n : ℝ)⁻¹ * ∑ i, ‖u i - ∑ a, ⟪v a, u i⟫_ℝ • v a‖ ^ 2) +
              Real.sqrt (∫ z, ‖z - ∑ a, ⟪v a, z⟫_ℝ • v a‖ ^ 2 ∂ν)) <
          ‖(n : ℝ)⁻¹ • ∑ i, ∑ j, (q.1 i j / Real.sqrt 2) • (u i - u j) - q.2‖}).toReal ≤
          3 * η := by
  haveI := hν.1
  have hX : Measurable (Function.uncurry fun (u : Fin n → H) (h : Fin n → Fin n → ℝ) =>
      cP v (Gb u h)) := (cPG_cont v).measurable
  obtain ⟨κ, hκ, h1, h2, h3⟩ := kernel_gluing (multLaw n) ν (fun u h => cP v (Gb u h)) hX
    (cP v) (cP v).continuous.measurable (gam hn v Sig) (gam_fst hn v Sig)
    (gam_snd hn v Sig hsym hpos ν hν)
  refine ⟨κ, hκ, h1, h2, fun u => ?_⟩
  -- notation
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 3 + Real.sqrt (2 * Real.log (1 / η)) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ a, ∑ b, (Shat v n u a b - Smat v Sig a b) ^ 2 := ⟨_, rfl⟩
  have hD' : (∑ a, ∑ b,
      ((n : ℝ)⁻¹ * ∑ i, ⟪v a, u i⟫_ℝ * ⟪v b, u i⟫_ℝ -
        ⟪v a, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ * ⟪v b, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ -
        ⟪v a, Sig (v b)⟫_ℝ) ^ 2) = D := by
    rw [hD]; rfl
  obtain ⟨s1, hs1⟩ : ∃ s1 : ℝ, s1 = (k : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.sqrt D) :=
    ⟨_, rfl⟩
  obtain ⟨s2, hs2⟩ : ∃ s2 : ℝ,
      s2 = Real.sqrt ((n : ℝ)⁻¹ * ∑ i, ‖u i - ∑ a, ⟪v a, u i⟫_ℝ • v a‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨s3, hs3⟩ : ∃ s3 : ℝ, s3 = Real.sqrt (∫ z, ‖z - ∑ a, ⟪v a, z⟫_ℝ • v a‖ ^ 2 ∂ν) :=
    ⟨_, rfl⟩
  rw [hD', ← hc, ← hs1, ← hs2, ← hs3]
  -- the three events
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin k) (Fin k) ℝ,
      M = CFC.sqrt (Shat v n u) - CFC.sqrt (Smat v Sig) := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ A1 : Set ((Fin n → Fin n → ℝ) × H),
      A1 = {q | c * s1 < ‖cP v (Gb u q.1) - cP v q.2‖} := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A2 : Set ((Fin n → Fin n → ℝ) × H),
      A2 = Prod.fst ⁻¹' {h | c * s2 < ‖resL v (Gb u h)‖} := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ A3 : Set ((Fin n → Fin n → ℝ) × H),
      A3 = Prod.snd ⁻¹' {z | c * s3 < ‖resL v z‖} := ⟨_, rfl⟩
  have hsub : {q : (Fin n → Fin n → ℝ) × H | c * (s1 + s2 + s3) <
      ‖(n : ℝ)⁻¹ • ∑ i, ∑ j, (q.1 i j / Real.sqrt 2) • (u i - u j) - q.2‖} ⊆ A1 ∪ A2 ∪ A3 := by
    intro q hq
    simp only [Set.mem_setOf_eq] at hq
    have e : (n : ℝ)⁻¹ • ∑ i, ∑ j, (q.1 i j / Real.sqrt 2) • (u i - u j) - q.2 =
        embf v (cP v (Gb u q.1) - cP v q.2) + (resL v (Gb u q.1) - resL v q.2) := by
      rw [embf_sub]
      have d1 := decomp v (Gb u q.1)
      have d2 := decomp v q.2
      rw [show (n : ℝ)⁻¹ • ∑ i, ∑ j, (q.1 i j / Real.sqrt 2) • (u i - u j) = Gb u q.1 from rfl]
      conv_lhs => rw [d1, d2]
      abel
    have hw : ‖(n : ℝ)⁻¹ • ∑ i, ∑ j, (q.1 i j / Real.sqrt 2) • (u i - u j) - q.2‖ ≤
        ‖cP v (Gb u q.1) - cP v q.2‖ + ‖resL v (Gb u q.1)‖ + ‖resL v q.2‖ := by
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_embf hv]
      have et : WithLp.toLp 2 (WithLp.ofLp (cP v (Gb u q.1)) - WithLp.ofLp (cP v q.2)) =
          cP v (Gb u q.1) - cP v q.2 := by simp
      rw [et]
      have := norm_sub_le (resL v (Gb u q.1)) (resL v q.2)
      linarith
    rcases three_split c s1 s2 s3 _ hc0 hq _ _ _ hw with h | h | h
    · left; left; rw [hA1]; exact h
    · left; right; rw [hA2]; exact h
    · right; rw [hA3]; exact h
  -- bounds on each event
  have hm1 := pair_meas v u
  have hFm : Measurable fun ξ : EuclideanSpace ℝ (Fin k) => Fc v Sig (u, ξ) :=
    ((Fc_cont hn v Sig).comp (Continuous.prodMk continuous_const continuous_id)).measurable
  have hB : MeasurableSet {p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) |
      c * s1 < ‖p.1 - p.2‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  have e1 : κ u A1 = (stdGaussian (EuclideanSpace ℝ (Fin k)))
      {ξ | c * s1 < ‖mv M ξ‖} := by
    have : A1 = (fun p : (Fin n → Fin n → ℝ) × H => (cP v (Gb u p.1), cP v p.2)) ⁻¹'
        {p | c * s1 < ‖p.1 - p.2‖} := by rw [hA1]; rfl
    rw [this, ← Measure.map_apply hm1 hB, h3 u, gam_apply, Measure.map_apply hFm hB]
    congr 1
    ext ξ
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Fc, hM, mv]
    rw [← WithLp.toLp_sub, Matrix.sub_mulVec]
  have e2 : κ u A2 = (multLaw n) {h | c * s2 < ‖resL v (Gb u h)‖} := by
    rw [hA2, ← Measure.map_apply measurable_fst, h1 u]
    exact measurableSet_lt measurable_const
      (continuous_norm.comp ((resL v).continuous.comp
        (Gb_cont.comp (Continuous.prodMk continuous_const continuous_id)))).measurable
  have e3 : κ u A3 = ν {z | c * s3 < ‖resL v z‖} := by
    rw [hA3, ← Measure.map_apply measurable_snd, h2 u]
    exact measurableSet_lt measurable_const (by fun_prop)
  -- E1
  have hMs : ∑ a, ∑ b, M a b ^ 2 ≤ s1 ^ 2 := by
    have hps := powers_stormer (Shat v n u) (Smat v Sig) (Shat_psd hn v u)
      (Smat_psd v Sig hsym hpos)
    rw [Fintype.card_fin] at hps
    have hD0 : 0 ≤ D := by rw [hD]; positivity
    rw [hs1, mul_pow, k_quarter, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have eD : ∑ i, ∑ j, (Shat v n u i j - Smat v Sig i j) ^ 2 = D := hD.symm
    rw [eD] at hps
    have eM : ∑ a, ∑ b, M a b ^ 2 =
        ∑ i, ∑ j, (CFC.sqrt (Shat v n u) i j - CFC.sqrt (Smat v Sig) i j) ^ 2 := by
      rw [hM]; rfl
    rw [eM]; exact hps
  have hs10 : 0 ≤ s1 := by rw [hs1]; positivity
  have t1 := tail_E1 M s1 hs10 hMs η hη0 hη1
  have t2 := tail_E2 hn v u η hη0 hη1
  have t3 := tail_E3 v Sig hpos ν hν η hη0 hη1
  rw [← hc] at t1 t2 t3
  rw [← hs2] at t2
  rw [← hs3] at t3
  rw [← e1] at t1
  rw [← e2] at t2
  rw [← e3] at t3
  have hle : κ u {q : (Fin n → Fin n → ℝ) × H | c * (s1 + s2 + s3) <
      ‖(n : ℝ)⁻¹ • ∑ i, ∑ j, (q.1 i j / Real.sqrt 2) • (u i - u j) - q.2‖} ≤
      κ u A1 + κ u A2 + κ u A3 :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))
  have hf : ∀ A, κ u A ≠ ⊤ := fun A => measure_ne_top _ _
  calc (κ u _).toReal ≤ (κ u A1 + κ u A2 + κ u A3).toReal :=
        ENNReal.toReal_mono (by simp [hf]) hle
    _ = (κ u A1).toReal + (κ u A2).toReal + (κ u A3).toReal := by
        rw [ENNReal.toReal_add (by simp [hf]) (hf _), ENNReal.toReal_add (hf _) (hf _)]
    _ ≤ η + η + η := by linarith
    _ = 3 * η := by ring

end Main

end UniformKIV.PB1

open UniformKIV.PB1 in
theorem solution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (Sig : H →L[ℝ] H) (hsym : ∀ x y : H, ⟪Sig x, y⟫_ℝ = ⟪x, Sig y⟫_ℝ)
    (hpos : ∀ x : H, 0 ≤ ⟪x, Sig x⟫_ℝ) (ν : Measure H) (hν : IsGaussianWithCov ν Sig)
    (n k : ℕ) (hn : 1 ≤ n) (v : Fin k → H) (hv : Orthonormal ℝ v)
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ κ : Kernel (Fin n → H) ((Fin n → Fin n → ℝ) × H), IsMarkovKernel κ ∧
      (∀ u, (κ u).map Prod.fst = multLaw n) ∧ (∀ u, (κ u).map Prod.snd = ν) ∧
      ∀ u : Fin n → H,
        (κ u {q | (3 + Real.sqrt (2 * Real.log (1 / η))) *
            ((k : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.sqrt (∑ a, ∑ b,
                ((n : ℝ)⁻¹ * ∑ i, ⟪v a, u i⟫_ℝ * ⟪v b, u i⟫_ℝ -
                  ⟪v a, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ * ⟪v b, (n : ℝ)⁻¹ • ∑ i, u i⟫_ℝ -
                  ⟪v a, Sig (v b)⟫_ℝ) ^ 2)) +
              Real.sqrt ((n : ℝ)⁻¹ * ∑ i, ‖u i - ∑ a, ⟪v a, u i⟫_ℝ • v a‖ ^ 2) +
              Real.sqrt (∫ z, ‖z - ∑ a, ⟪v a, z⟫_ℝ • v a‖ ^ 2 ∂ν)) <
          ‖(n : ℝ)⁻¹ • ∑ i, ∑ j, (q.1 i j / Real.sqrt 2) • (u i - u j) - q.2‖}).toReal ≤ 3 * η :=
  bootstrap_abstract_bound_main Sig hsym hpos ν hν n k hn v hv η hη0 hη1
