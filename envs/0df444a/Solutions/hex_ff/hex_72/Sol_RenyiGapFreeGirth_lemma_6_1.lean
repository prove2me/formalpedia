-- Prove2me | solution 1 for RenyiGapFreeGirth.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:48:49.362064+00:00
-- url     : https://prove2.me/submissions/48302ea9-62a9-4e6b-9e94-7b0581385f75

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_a7.hex_be.Def_RenyiGapFreeGirth_Filter

section sec_Cheb

open Polynomial

namespace L61

/-- coefficientwise nonnegative polynomial -/
def NN (p : ℝ[X]) : Prop := ∀ k, 0 ≤ p.coeff k

lemma NN.add {p q : ℝ[X]} (hp : NN p) (hq : NN q) : NN (p + q) := by
  intro k; rw [coeff_add]; exact add_nonneg (hp k) (hq k)

lemma NN.mul {p q : ℝ[X]} (hp : NN p) (hq : NN q) : NN (p * q) := by
  intro k; rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)

lemma NN.X_mul {p : ℝ[X]} (hp : NN p) : NN (X * p) := by
  intro k
  cases k with
  | zero => simp
  | succ k => rw [coeff_X_mul]; exact hp k

lemma NN_one : NN (1 : ℝ[X]) := by
  intro k; rw [coeff_one]; split_ifs <;> norm_num

lemma NN_X : NN (X : ℝ[X]) := by
  intro k; rw [coeff_X]; split_ifs <;> norm_num

lemma NN.eval_nonneg {p : ℝ[X]} (hp : NN p) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ p.eval s := by
  rw [eval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (pow_nonneg hs i)

lemma NN.eval_mono {p : ℝ[X]} (hp : NN p) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    p.eval s ≤ p.eval t := by
  rw [eval_eq_sum_range, eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst i) (hp i)

/-- shifted Chebyshev polynomials `S n = T_n(1 + X)` -/
noncomputable def S (n : ℕ) : ℝ[X] := (Chebyshev.T ℝ (n : ℤ)).comp (X + 1)

lemma S_zero : S 0 = 1 := by simp [S]

lemma S_one : S 1 = X + 1 := by simp [S]

lemma S_add_two (n : ℕ) : S (n + 2) = 2 * (X + 1) * S (n + 1) - S n := by
  have h := Chebyshev.T_add_two ℝ (n : ℤ)
  simp only [S]
  have e1 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
  have e2 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
  rw [e1, e2, h]
  simp [sub_comp, mul_comp]

lemma S_NN_aux (n : ℕ) : NN (S (n + 1)) ∧ NN (S (n + 1) - S n) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [S_one]; exact NN_X.add NN_one
    · rw [S_one, S_zero]; simpa using NN_X
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hd : S (n + 1 + 1) - S (n + 1) = (S (n + 1) - S n) + (X * S (n + 1) + X * S (n + 1)) := by
      rw [show n + 1 + 1 = n + 2 by ring, S_add_two]; ring
    have h3 : NN (S (n + 1 + 1) - S (n + 1)) := by
      rw [hd]; exact h2.add (h1.X_mul.add h1.X_mul)
    refine ⟨?_, h3⟩
    have : S (n + 1 + 1) = S (n + 1) + (S (n + 1 + 1) - S (n + 1)) := by ring
    rw [this]; exact h1.add h3

lemma S_NN (n : ℕ) : NN (S n) := by
  cases n with
  | zero => rw [S_zero]; exact NN_one
  | succ n => exact (S_NN_aux n).1

lemma S_eval (n : ℕ) (s : ℝ) : (S n).eval s = (Chebyshev.T ℝ (n : ℤ)).eval (s + 1) := by
  simp [S, eval_comp]

lemma S_eval_zero (n : ℕ) : (S n).eval 0 = 1 := by
  rw [S_eval]; simp [Chebyshev.T_eval_one]

/-- closed form at `(u + u⁻¹)/2` -/
lemma T_eval_half (u : ℝ) (hu : u ≠ 0) (n : ℕ) :
    (Chebyshev.T ℝ (n : ℤ)).eval ((u + u⁻¹) / 2) = (u ^ n + u⁻¹ ^ n) / 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simp
    | k + 2, ih =>
      have e1 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      have e2 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [e1, Chebyshev.T_add_two]
      have hk1 := ih (k + 1) (by omega)
      have hk0 := ih k (by omega)
      rw [e2] at hk1
      simp only [eval_sub, eval_mul, eval_X, hk1, hk0]
      have : eval ((u + u⁻¹) / 2) (2 : ℝ[X]) = 2 := by
        simp [eval_ofNat]
      rw [this]
      have huv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
      linear_combination ((u⁻¹) ^ k + u ^ k) / 2 * huv


lemma convexOn_finset_sum {ι : Type*} (t : Finset ι) (f : ι → ℝ → ℝ) (s : Set ℝ) (hs : Convex ℝ s)
    (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) : ConvexOn ℝ s (fun x => ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have := h1.add h2
    refine this.congr fun x _ => ?_
    simp [Finset.sum_insert ha]

lemma NN.convexOn {p : ℝ[X]} (hp : NN p) : ConvexOn ℝ (Set.Ici 0) (fun s => p.eval s) := by
  have : (fun s => p.eval s) = fun s => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * s ^ i := by
    funext s; rw [eval_eq_sum_range]
  rw [this]
  refine convexOn_finset_sum _ _ _ (convex_Ici 0) fun i _ => ?_
  exact (convexOn_pow i).smul (hp i)

/-- the ramp `max (y - B) 0 / B` -/
noncomputable def ramp (B y : ℝ) : ℝ := max (y - B) 0 / B

lemma ramp_nonneg {B : ℝ} (hB : 0 < B) (y : ℝ) : 0 ≤ ramp B y :=
  div_nonneg (le_max_right _ _) hB.le

lemma ramp_convex {B : ℝ} (hB : 0 < B) : ConvexOn ℝ Set.univ (ramp B) := by
  have h1 : ConvexOn ℝ Set.univ (fun y : ℝ => y - B) :=
    (convexOn_id convex_univ).sub (concaveOn_const B convex_univ)
  have h2 : ConvexOn ℝ Set.univ (fun _ : ℝ => (0 : ℝ)) := convexOn_const 0 convex_univ
  have h3 := (h1.sup h2).smul (inv_nonneg.mpr hB.le)
  refine h3.congr fun y _ => ?_
  simp [ramp, div_eq_inv_mul]

lemma ramp_mono {B : ℝ} (hB : 0 < B) : Monotone (ramp B) := by
  intro x y hxy
  unfold ramp
  apply div_le_div_of_nonneg_right _ hB.le
  exact max_le_max (by linarith) le_rfl

lemma ramp_image {B : ℝ} (hB : 0 < B) : ramp B '' Set.univ = Set.Ici 0 := by
  ext s
  simp only [Set.image_univ, Set.mem_range, Set.mem_Ici]
  constructor
  · rintro ⟨y, rfl⟩; exact ramp_nonneg hB y
  · intro hs
    refine ⟨B + B * s, ?_⟩
    unfold ramp
    have : B + B * s - B = B * s := by ring
    rw [this, max_eq_left (mul_nonneg hB.le hs)]
    field_simp

lemma ramp_of_le {B y : ℝ} (hB : 0 < B) (hy : y ≤ B) : ramp B y = 0 := by
  unfold ramp; rw [max_eq_right (by linarith)]; simp

lemma ramp_of_ge {B y : ℝ} (hB : 0 < B) (hy : B ≤ y) : ramp B y + 1 = B⁻¹ * y := by
  unfold ramp; rw [max_eq_left (by linarith)]; field_simp; ring

/-- the convex minorant `g` -/
noncomputable def gmin (m : ℕ) (B y : ℝ) : ℝ := ((S m) ^ 2).eval (ramp B y) - 1

lemma NN_S_sq (m : ℕ) : NN ((S m) ^ 2) := by
  rw [sq]; exact (S_NN m).mul (S_NN m)

lemma gmin_convex (m : ℕ) {B : ℝ} (hB : 0 < B) : ConvexOn ℝ Set.univ (gmin m B) := by
  have hG := (NN_S_sq m).convexOn
  have hmono : MonotoneOn (fun s => ((S m) ^ 2).eval s) (ramp B '' Set.univ) := by
    rw [ramp_image hB]
    intro s hs t _ hst
    exact (NN_S_sq m).eval_mono hs hst
  have hc := (ConvexOn.comp (by rw [ramp_image hB]; exact hG) (ramp_convex hB) hmono).add_const (-1)
  refine hc.congr fun y _ => ?_
  simp [gmin, sub_eq_add_neg]

lemma gmin_zero (m : ℕ) {B : ℝ} (hB : 0 < B) : gmin m B 0 = 0 := by
  unfold gmin
  rw [ramp_of_le hB hB.le, eval_pow, S_eval_zero]; norm_num

lemma gmin_mono (m : ℕ) {B : ℝ} (hB : 0 < B) : Monotone (gmin m B) := by
  intro x y hxy
  unfold gmin
  have := (NN_S_sq m).eval_mono (ramp_nonneg hB x) (ramp_mono hB hxy)
  linarith

lemma gmin_le (m : ℕ) {B : ℝ} (hB : 0 < B) (y : ℝ) :
    gmin m B y ≤ ((Chebyshev.T ℝ (m : ℤ)).eval (B⁻¹ * y)) ^ 2 := by
  unfold gmin
  rcases le_total y B with h | h
  · rw [ramp_of_le hB h, eval_pow, S_eval_zero]; nlinarith [sq_nonneg ((Chebyshev.T ℝ (m : ℤ)).eval (B⁻¹ * y))]
  · rw [eval_pow, S_eval, ramp_of_ge hB h]; linarith

lemma gmin_at (m : ℕ) {B : ℝ} (hB : 0 < B) {u : ℝ} (hu : 1 < u) :
    gmin m B (B * ((u + u⁻¹) / 2)) = ((u ^ m + u⁻¹ ^ m) / 2) ^ 2 - 1 := by
  have hu0 : u ≠ 0 := by positivity
  have hc : 1 ≤ (u + u⁻¹) / 2 := by
    have : 0 < u := by linarith
    have h2 : u + u⁻¹ - 2 = (u - 1) ^ 2 / u := by field_simp; ring
    have h3 : 0 ≤ (u - 1) ^ 2 / u := by positivity
    linarith
  unfold gmin
  have hge : B ≤ B * ((u + u⁻¹) / 2) := by nlinarith
  rw [eval_pow, S_eval, ramp_of_ge hB hge]
  rw [show B⁻¹ * (B * ((u + u⁻¹) / 2)) = (u + u⁻¹) / 2 by field_simp]
  rw [T_eval_half u hu0 m]

lemma gmin_scale (m : ℕ) {B : ℝ} (hB : 0 < B) {t : ℝ} (ht : 1 ≤ t) (y : ℝ) :
    t * gmin m B y ≤ gmin m B (t * y) := by
  have hc := gmin_convex m hB
  have ht0 : 0 < t := by linarith
  have ha : (0 : ℝ) ≤ t⁻¹ := inv_nonneg.mpr ht0.le
  have hb : (0 : ℝ) ≤ 1 - t⁻¹ := by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ ht
  have h := hc.2 (Set.mem_univ (t * y)) (Set.mem_univ 0) ha hb (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, gmin_zero m hB] at h
  rw [show t⁻¹ * (t * y) = y by field_simp] at h
  have := mul_le_mul_of_nonneg_left h ht0.le
  rw [show t * (t⁻¹ * gmin m B (t * y)) = gmin m B (t * y) by field_simp] at this
  exact this

end L61
end sec_Cheb

section sec_Jensen

open Matrix

namespace L61

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- quadratic form of a Hermitian functional calculus -/
lemma quad_cfc {H : Matrix n n ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) (ψ : n → ℂ) :
    star ψ ⬝ᵥ (cfc f H *ᵥ ψ) =
      ∑ k, ((f (hH.eigenvalues k) * ‖(star (hH.eigenvectorUnitary : Matrix n n ℂ) *ᵥ ψ) k‖ ^ 2 : ℝ) : ℂ) := by
  rw [hH.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  set c : n → ℂ := star U *ᵥ ψ
  have h1 : (U * diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues) * star U) *ᵥ ψ =
      U *ᵥ (diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues) *ᵥ c) := by
    simp only [c, mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, dotProduct_mulVec]
  have h2 : star ψ ᵥ* U = star c := by
    simp only [c, star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [h2]
  simp only [dotProduct, mulVec_diagonal, Function.comp_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [← Complex.conj_mul']
  simp only [RCLike.star_def]
  change (starRingEnd ℂ) (c k) * (((f (hH.eigenvalues k) : ℝ) : ℂ) * c k) = _
  ring

/-- spectral Jensen inequality -/
lemma jensen_cfc {H : Matrix n n ℂ} (hH : H.IsHermitian) (f g : ℝ → ℝ)
    (hg : ConvexOn ℝ Set.univ g) (hfg : ∀ y, g y ≤ f y) (ψ : n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    g (star ψ ⬝ᵥ (H *ᵥ ψ)).re ≤ (star ψ ⬝ᵥ (cfc f H *ᵥ ψ)).re := by
  set w : n → ℝ := fun k => ‖(star (hH.eigenvectorUnitary : Matrix n n ℂ) *ᵥ ψ) k‖ ^ 2
  have hw0 : ∀ k ∈ Finset.univ, 0 ≤ w k := fun k _ => by positivity
  have hw1 : ∑ k, w k = 1 := by
    have h := quad_cfc hH (fun _ => 1) ψ
    rw [cfc_const_one ℝ H, one_mulVec, hψ] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, one_mul, Complex.re_sum, Complex.ofReal_re] at h'
    exact h'.symm
  have hH' : (star ψ ⬝ᵥ (H *ᵥ ψ)).re = ∑ k, w k • hH.eigenvalues k := by
    have h := quad_cfc hH id ψ
    rw [cfc_id ℝ H] at h
    rw [h]
    simp only [Complex.re_sum, Complex.ofReal_re, id, smul_eq_mul, w]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hF : (star ψ ⬝ᵥ (cfc f H *ᵥ ψ)).re = ∑ k, w k * f (hH.eigenvalues k) := by
    rw [quad_cfc hH f ψ]
    simp only [Complex.re_sum, Complex.ofReal_re, w]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hH', hF]
  calc g (∑ k, w k • hH.eigenvalues k) ≤ ∑ k, w k • g (hH.eigenvalues k) :=
        hg.map_sum_le hw0 hw1 (fun k _ => Set.mem_univ _)
    _ ≤ ∑ k, w k * f (hH.eigenvalues k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hfg _) (hw0 k (Finset.mem_univ _))

/-- the squared Chebyshev matrix as a functional calculus -/
lemma cheb_sq_eq_cfc {H : Matrix n n ℂ} (hH : H.IsHermitian) (B : ℝ) (m : ℕ) :
    (Polynomial.aeval (((B : ℂ))⁻¹ • H) (Polynomial.Chebyshev.T ℂ (m : ℤ))) ^ 2 =
      cfc (fun y => ((Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (B⁻¹ * y)) ^ 2) H := by
  have hsa : IsSelfAdjoint H := hH
  rw [← Polynomial.Chebyshev.map_T (algebraMap ℝ ℂ), Polynomial.aeval_map_algebraMap]
  have hs : ((B : ℂ))⁻¹ • H = (B⁻¹ : ℝ) • H := by
    rw [← Complex.ofReal_inv, Complex.coe_smul]
  rw [hs, ← cfc_polynomial (Polynomial.Chebyshev.T ℝ (m : ℤ)) ((B⁻¹ : ℝ) • H) ((IsSelfAdjoint.all (B⁻¹ : ℝ)).smul hsa)]
  rw [← cfc_comp_smul (B⁻¹ : ℝ) (fun y => (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval y) H]
  rw [← cfc_pow (fun y => (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (B⁻¹ • y)) 2 H]
  rfl

end L61
end sec_Jensen

section sec_Sphere

open MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise

namespace L61


lemma vol_ball_pos (d : ℕ) : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) (ball 0 1) :=
  measure_ball_pos _ _ one_pos

lemma toSphere_univ_ne_zero (d : ℕ) (hd : 1 ≤ d) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ ≠ 0 := by
  rw [Measure.toSphere_apply_univ]
  refine mul_ne_zero ?_ (vol_ball_pos d).ne'
  simp; omega

lemma toSphere_univ_ne_top (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _

instance sphere_prob (d : ℕ) [Fact (1 ≤ d)] :
    IsProbabilityMeasure (RenyiGapFreeGirth.sphereMeasure (Fin d)) := by
  constructor
  simp only [RenyiGapFreeGirth.sphereMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (toSphere_univ_ne_zero d Fact.out) (toSphere_univ_ne_top d)

/-- the key cone inequality -/
lemma cone_ineq {d : ℕ} (w y : EuclideanSpace ℝ (Fin d)) (hw : ‖w‖ = 1) (hy : dist y ((11 / 12 : ℝ) • w) < 1 / 12) :
    (127 / 128 : ℝ) * ‖y‖ ≤ ⟪y, w⟫ := by
  set e : EuclideanSpace ℝ (Fin d) := y - (11 / 12 : ℝ) • w
  have hye : y = (11 / 12 : ℝ) • w + e := by simp [e]
  have he : ‖e‖ < 1 / 12 := by rw [dist_eq_norm] at hy; exact hy
  set t : ℝ := ⟪e, w⟫
  have ht : |t| ≤ ‖e‖ := by
    have := abs_real_inner_le_norm e w
    rw [hw, mul_one] at this; exact this
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have hinner : ⟪y, w⟫ = 11 / 12 + t := by
    rw [hye, inner_add_left, real_inner_smul_left, hww, mul_one]
  have hnorm : ‖y‖ ^ 2 = (11 / 12 : ℝ) ^ 2 + 2 * (11 / 12 : ℝ) * t + ‖e‖ ^ 2 := by
    rw [hye, norm_add_sq_real, norm_smul, real_inner_smul_left, hw]
    simp only [Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num), real_inner_comm]
    ring
  have ht1 : -(1 / 12 : ℝ) < t := by have := (abs_le.mp ht).1; linarith
  have ht2 : t < 1 / 12 := by have := (abs_le.mp ht).2; linarith
  have hpos : 0 < 11 / 12 + t := by linarith
  have hE : ‖e‖ ^ 2 < (1 / 12) ^ 2 := by
    have := norm_nonneg e
    nlinarith
  have hte : t ^ 2 ≤ ‖e‖ ^ 2 := by
    have := sq_abs t ▸ (pow_le_pow_left₀ (abs_nonneg t) ht 2)
    simpa using this
  have hsq : ((127 / 128 : ℝ) * ‖y‖) ^ 2 ≤ (11 / 12 + t) ^ 2 := by
    rw [mul_pow, hnorm]
    have h1 : (11 / 12 - 1 / 12 : ℝ) ^ 2 ≤ (11 / 12 + t) ^ 2 := by
      have : 0 ≤ (t + 1 / 12) * (2 * (11 / 12) + t - 1 / 12) := by
        apply mul_nonneg <;> linarith
      nlinarith
    have key : (11 / 12 + t) ^ 2 - (127 / 128 : ℝ) ^ 2 * ((11 / 12 : ℝ) ^ 2 + 2 * (11 / 12) * t + ‖e‖ ^ 2) =
        (1 - (127 / 128 : ℝ) ^ 2) * (11 / 12 + t) ^ 2 - (127 / 128 : ℝ) ^ 2 * (‖e‖ ^ 2 - t ^ 2) := by
      ring
    have h2 : (1 - (127 / 128 : ℝ) ^ 2) * (11 / 12 - 1 / 12 : ℝ) ^ 2 - (127 / 128 : ℝ) ^ 2 * (1 / 12) ^ 2 > 0 := by
      norm_num
    nlinarith
  rw [hinner]
  exact (pow_le_pow_iff_left₀ (by positivity) hpos.le (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

/-- the cap -/
def cap {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := {x | (127 / 128 : ℝ) ≤ ⟪(x : EuclideanSpace ℝ (Fin d)), w⟫}

lemma cap_measurable {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : MeasurableSet (cap w) := by
  unfold cap
  exact measurableSet_le measurable_const
    ((continuous_subtype_val.inner continuous_const).measurable)

lemma ball_subset_cone {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (hw : ‖w‖ = 1) :
    ball ((11 / 12 : ℝ) • w) (1 / 12) ⊆ Set.Ioo (0 : ℝ) 1 • (Subtype.val '' cap w) := by
  intro y hy
  rw [mem_ball] at hy
  have hcw : ‖(11 / 12 : ℝ) • w‖ = 11 / 12 := by rw [norm_smul, hw]; norm_num
  have hy1 : ‖y‖ < 1 := by
    have h := dist_triangle y ((11 / 12 : ℝ) • w) 0
    rw [dist_zero_right, dist_zero_right, hcw] at h
    linarith
  have hy0 : 0 < ‖y‖ := by
    have h := dist_triangle ((11 / 12 : ℝ) • w) y 0
    rw [dist_zero_right, dist_zero_right, hcw, dist_comm] at h
    linarith
  have hcone := cone_ineq w y hw hy
  have hz : ‖y‖⁻¹ • y ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
  let z : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := ⟨‖y‖⁻¹ • y, hz⟩
  have hzc : z ∈ cap w := by
    show (127 / 128 : ℝ) ≤ ⟪‖y‖⁻¹ • y, w⟫
    rw [real_inner_smul_left, le_inv_mul_iff₀ hy0]
    linarith
  refine Set.mem_smul.mpr ⟨‖y‖, ⟨hy0, hy1⟩, ‖y‖⁻¹ • y, ⟨z, hzc, rfl⟩, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]

lemma cap_measure {d : ℕ} (hd : 1 ≤ d) (w : EuclideanSpace ℝ (Fin d)) (hw : ‖w‖ = 1) :
    ENNReal.ofReal ((1 / 12 : ℝ) ^ d) ≤ RenyiGapFreeGirth.sphereMeasure (Fin d) (cap w) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by rw [hdim]; omega
    exact Module.nontrivial_of_finrank_pos this
  simp only [RenyiGapFreeGirth.sphereMeasure, Measure.smul_apply, smul_eq_mul]
  rw [Measure.toSphere_apply' _ (cap_measurable w), Measure.toSphere_apply_univ]
  have hsub := measure_mono (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (ball_subset_cone w hw)
  rw [Measure.addHaar_ball _ _ (by norm_num : (0 : ℝ) ≤ 1 / 12), hdim] at hsub
  set V := (volume : Measure (EuclideanSpace ℝ (Fin d))) (ball 0 1)
  have hV0 : V ≠ 0 := (vol_ball_pos d).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hd0 : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ENNReal)) ≠ 0 := by rw [hdim]; simp; omega
  have hdt : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ENNReal)) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ENNReal.ofReal ((1 / 12 : ℝ) ^ d)
      = ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ENNReal) * V)⁻¹ *
          ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ENNReal) * (ENNReal.ofReal ((1 / 12 : ℝ) ^ d) * V)) := by
        rw [show ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ENNReal)) * (ENNReal.ofReal ((1 / 12 : ℝ) ^ d) * V) =
            ENNReal.ofReal ((1 / 12 : ℝ) ^ d) * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ENNReal) * V) by ring]
        rw [← mul_assoc, mul_comm _ (ENNReal.ofReal _), mul_assoc,
          ENNReal.inv_mul_cancel (mul_ne_zero hd0 hV0) (ENNReal.mul_ne_top hdt hVt), mul_one]
    _ ≤ _ := by gcongr

end L61
end sec_Sphere

section sec_Avg

open MeasureTheory Metric Matrix

namespace L61

variable {d : ℕ} {ι : Type*} [Fintype ι]

lemma integrable_sphere [IsFiniteMeasure (RenyiGapFreeGirth.sphereMeasure (Fin d))]
    {E : Type*} [NormedAddCommGroup E]
    (f : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → E) (hf : Continuous f) :
    Integrable f (RenyiGapFreeGirth.sphereMeasure (Fin d)) :=
  hf.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport f) (Set.subset_univ _))

lemma quad_sphereAvg [IsFiniteMeasure (RenyiGapFreeGirth.sphereMeasure (Fin d))]
    (f : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ) (hf : Continuous f) (ψ : ι → ℂ) :
    star ψ ⬝ᵥ (RenyiGapFreeGirth.sphereAvg f *ᵥ ψ) =
      ∫ x, star ψ ⬝ᵥ (f (x : EuclideanSpace ℝ (Fin d)) *ᵥ ψ) ∂(RenyiGapFreeGirth.sphereMeasure (Fin d)) := by
  have hint : ∀ i j, Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      f (x : EuclideanSpace ℝ (Fin d)) i j) (RenyiGapFreeGirth.sphereMeasure (Fin d)) := by
    intro i j
    apply integrable_sphere
    exact ((continuous_apply j).comp ((continuous_apply i).comp hf)).comp continuous_subtype_val
  simp only [RenyiGapFreeGirth.sphereAvg, dotProduct, mulVec, Matrix.of_apply]
  have hrow : ∀ i, Integrable (fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      ∑ j, f (x : EuclideanSpace ℝ (Fin d)) i j * ψ j) (RenyiGapFreeGirth.sphereMeasure (Fin d)) :=
    fun i => integrable_finsetSum _ fun j _ => (hint i j).mul_const _
  symm
  rw [integral_finsetSum _ fun i _ => (hrow i).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ => (hint i j).mul_const _]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const]

lemma herm_sphereAvg (f : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ) (hf : ∀ x, (f x).IsHermitian) :
    (RenyiGapFreeGirth.sphereAvg f).IsHermitian := by
  ext i j
  simp only [RenyiGapFreeGirth.sphereAvg, conjTranspose_apply, Matrix.of_apply]
  rw [show star (∫ x, f (x : EuclideanSpace ℝ (Fin d)) j i ∂(RenyiGapFreeGirth.sphereMeasure (Fin d))) =
      (starRingEnd ℂ) (∫ x, f (x : EuclideanSpace ℝ (Fin d)) j i ∂(RenyiGapFreeGirth.sphereMeasure (Fin d))) from rfl]
  rw [← integral_conj]
  congr 1; funext x
  have := congrFun (congrFun (hf (x : EuclideanSpace ℝ (Fin d))) i) j
  rw [conjTranspose_apply] at this
  exact this

end L61
end sec_Avg

open Matrix
open scoped ComplexOrder RealInnerProductSpace
open RenyiGapFreeGirth

namespace L61

lemma quad_Tx {ι : Type*} [Fintype ι] {d : ℕ} (X : Fin d → Matrix ι ι ℂ) (x : EuclideanSpace ℝ (Fin d))
    (ψ : ι → ℂ) :
    star ψ ⬝ᵥ ((∑ a, (x.ofLp a : ℂ) • X a) *ᵥ ψ) = ∑ a, (x.ofLp a : ℂ) * (star ψ ⬝ᵥ (X a *ᵥ ψ)) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma quad_smul {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (ψ : ι → ℂ) (s : ℝ) :
    star ((s : ℂ) • ψ) ⬝ᵥ (M *ᵥ ((s : ℂ) • ψ)) = ((s ^ 2 : ℝ) : ℂ) * (star ψ ⬝ᵥ (M *ᵥ ψ)) := by
  rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

lemma star_dot_self_eq {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    star ψ ⬝ᵥ ψ = ((∑ i, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul']

lemma herm_quad_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (ψ : ι → ℂ)
    (h : 0 ≤ (star ψ ⬝ᵥ (M *ᵥ ψ)).re) : 0 ≤ star ψ ⬝ᵥ (M *ᵥ ψ) := by
  rw [Complex.nonneg_iff]
  refine ⟨h, ?_⟩
  have := hM.im_star_dotProduct_mulVec_self ψ
  exact this.symm

end L61

open L61 in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (hd : 3 ≤ d) (X : Fin d → Matrix ι ι ℂ) (hX : ∀ a, (X a).IsHermitian)
    (m : ℕ) (hm : 1 ≤ m) (B C u : ℝ) (hB : 0 < B) (hC : 0 < C) (hu : 1 < u)
    (h115a : (u + u⁻¹) / 2 ≤ 127 * C / (128 * B)) (h115b : 4 ≤ u ^ (2 * m)) :
    let Tx : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ := fun x => ∑ a, (x.ofLp a : ℂ) • X a
    let α : ℝ := 2 ^ (4 * d + 3) * (u ^ (2 * m))⁻¹
    let R2 : Matrix ι ι ℂ := (α : ℂ) • sphereAvg (ι := Fin d) fun x =>
      (Polynomial.aeval (((B : ℂ))⁻¹ • Tx x) (Polynomial.Chebyshev.T ℂ (m : ℤ))) ^ 2
    R2.PosSemidef ∧
      ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
        LoewnerLE (-((C : ℂ) • (1 + R2))) (Tx x) ∧ LoewnerLE (Tx x) ((C : ℂ) • (1 + R2)) := by
  intro Tx α R2
  have : Fact (1 ≤ d) := ⟨by omega⟩
  set σ := sphereMeasure (Fin d) with hσ
  -- the matrices `T_x` are Hermitian
  have hT : ∀ x, (Tx x).IsHermitian := by
    intro x
    show IsSelfAdjoint (∑ a, ((x.ofLp a : ℝ) : ℂ) • X a)
    refine isSelfAdjoint_sum _ fun a _ => ?_
    have : ((x.ofLp a : ℝ) : ℂ) • X a = (x.ofLp a : ℝ) • X a := Complex.coe_smul _ _
    rw [this]
    exact IsSelfAdjoint.smul (IsSelfAdjoint.all _) (hX a)
  set Pf : ℝ → ℝ := fun y => ((Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (B⁻¹ * y)) ^ 2 with hPf
  set P : EuclideanSpace ℝ (Fin d) → Matrix ι ι ℂ := fun x =>
    (Polynomial.aeval (((B : ℂ))⁻¹ • Tx x) (Polynomial.Chebyshev.T ℂ (m : ℤ))) ^ 2 with hPdef
  have hP : ∀ x, P x = cfc Pf (Tx x) := fun x => cheb_sq_eq_cfc (hT x) B m
  have hPh : ∀ x, (P x).IsHermitian := by
    intro x; rw [hP x]
    exact (cfc_predicate Pf (Tx x) : IsSelfAdjoint (cfc Pf (Tx x)))
  have hTc : Continuous Tx := by
    show Continuous (fun x : EuclideanSpace ℝ (Fin d) => ∑ a, ((x.ofLp a : ℝ) : ℂ) • X a)
    refine continuous_finsetSum _ fun a _ => ?_
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) => ((x.ofLp a : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_apply a).comp (PiLp.continuous_ofLp 2 _))
    exact h1.smul continuous_const
  have hPc : Continuous P := by
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) => ((B : ℂ))⁻¹ • Tx x) :=
      (continuous_const_smul ((B : ℂ))⁻¹).comp hTc
    have h2 : Continuous (fun M : Matrix ι ι ℂ =>
        Polynomial.aeval M (Polynomial.Chebyshev.T ℂ (m : ℤ))) :=
      Polynomial.continuous_aeval _
    exact (h2.comp h1).pow 2
  -- quadratic form of `R₂`
  have hquad : ∀ ψ : ι → ℂ, star ψ ⬝ᵥ (R2 *ᵥ ψ) =
      (α : ℂ) * ∫ x, star ψ ⬝ᵥ (P (x : EuclideanSpace ℝ (Fin d)) *ᵥ ψ) ∂σ := by
    intro ψ
    simp only [R2]
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, quad_sphereAvg _ hPc]
  have hPint : ∀ ψ : ι → ℂ, MeasureTheory.Integrable
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
        star ψ ⬝ᵥ (P (x : EuclideanSpace ℝ (Fin d)) *ᵥ ψ)) σ := by
    intro ψ
    apply integrable_sphere
    exact continuous_const.dotProduct ((hPc.comp continuous_subtype_val).matrix_mulVec continuous_const)
  have hquadre : ∀ ψ : ι → ℂ, (star ψ ⬝ᵥ (R2 *ᵥ ψ)).re =
      α * ∫ x, (star ψ ⬝ᵥ (P (x : EuclideanSpace ℝ (Fin d)) *ᵥ ψ)).re ∂σ := by
    intro ψ
    rw [hquad ψ, Complex.re_ofReal_mul]
    congr 1
    exact (integral_re (hPint ψ)).symm
  -- nonnegativity of the integrand
  have hFnn : ∀ (ψ : ι → ℂ) (x : EuclideanSpace ℝ (Fin d)), 0 ≤ (star ψ ⬝ᵥ (P x *ᵥ ψ)).re := by
    intro ψ x
    rw [hP x, quad_cfc (hT x) Pf ψ, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Complex.ofReal_re]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hα0 : 0 ≤ α := by positivity
  have hR2nn : ∀ ψ : ι → ℂ, 0 ≤ (star ψ ⬝ᵥ (R2 *ᵥ ψ)).re := by
    intro ψ
    rw [hquadre ψ]
    exact mul_nonneg hα0 (MeasureTheory.integral_nonneg fun x => hFnn ψ _)
  have hR2herm : R2.IsHermitian := by
    show IsSelfAdjoint ((α : ℂ) • sphereAvg (ι := Fin d) P)
    rw [Complex.coe_smul]
    exact IsSelfAdjoint.smul (IsSelfAdjoint.all _) (herm_sphereAvg P hPh)
  have hR2psd : R2.PosSemidef :=
    posSemidef_iff_dotProduct_mulVec.mpr ⟨hR2herm, fun ψ => herm_quad_nonneg hR2herm ψ (hR2nn ψ)⟩
  -- the scalar estimate for unit vectors
  have key : ∀ ψ : ι → ℂ, star ψ ⬝ᵥ ψ = 1 → ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
      |(star ψ ⬝ᵥ (Tx x *ᵥ ψ)).re| ≤ C * (1 + (star ψ ⬝ᵥ (R2 *ᵥ ψ)).re) := by
    intro ψ hψ x hx
    set wv : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun a => (star ψ ⬝ᵥ (X a *ᵥ ψ)).re) with hwv
    have hTre : ∀ y : EuclideanSpace ℝ (Fin d), (star ψ ⬝ᵥ (Tx y *ᵥ ψ)).re = ⟪y, wv⟫ := by
      intro y
      simp only [Tx]
      rw [quad_Tx, Complex.re_sum, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.re_ofReal_mul]
      simp [wv, mul_comm]
    set v : ℝ := ‖wv‖ with hvdef
    have hCS : |⟪x, wv⟫| ≤ v := by
      have := abs_real_inner_le_norm x wv
      rwa [hx, one_mul] at this
    have hR := hR2nn ψ
    suffices hv : v ≤ C * (1 + (star ψ ⬝ᵥ (R2 *ᵥ ψ)).re) by
      rw [hTre x]; linarith
    by_cases hvC : v ≤ C
    · nlinarith
    rw [not_le] at hvC
    have hv0 : 0 < v := by linarith
    set wh : EuclideanSpace ℝ (Fin d) := v⁻¹ • wv with hwh_def
    have hwh : ‖wh‖ = 1 := by
      rw [hwh_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
    set L : ℝ := (v / C) * (u ^ (2 * m) / 8) with hL
    have hL0 : 0 ≤ L := by positivity
    have hgC : u ^ (2 * m) / 8 ≤ gmin m B (C * (127 / 128)) := by
      have h1 : B * ((u + u⁻¹) / 2) ≤ C * (127 / 128) := by
        have := mul_le_mul_of_nonneg_left h115a hB.le
        rw [show B * (127 * C / (128 * B)) = C * (127 / 128) by field_simp] at this
        exact this
      have h2 := gmin_mono m hB h1
      rw [gmin_at m hB hu] at h2
      have h3 : u ^ (2 * m) / 8 ≤ ((u ^ m + u⁻¹ ^ m) / 2) ^ 2 - 1 := by
        have hum : u ^ (2 * m) = (u ^ m) ^ 2 := by ring
        have hu0 : u ≠ 0 := by positivity
        have hab : u ^ m * u⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu0, one_pow]
        have e : ((u ^ m + u⁻¹ ^ m) / 2) ^ 2 - 1 - (u ^ m) ^ 2 / 8 =
            ((u ^ m) ^ 2 - 4) / 8 + (u⁻¹ ^ m) ^ 2 / 4 + (u ^ m * u⁻¹ ^ m - 1) / 2 := by ring
        rw [hab] at e
        rw [hum] at h115b ⊢
        have : 0 ≤ (u⁻¹ ^ m) ^ 2 / 4 := by positivity
        linarith
      linarith
    have hcapF : ∀ x' ∈ cap wh, L ≤ (star ψ ⬝ᵥ (P (x' : EuclideanSpace ℝ (Fin d)) *ᵥ ψ)).re := by
      intro x' hx'
      have hJ := jensen_cfc (hT (x' : EuclideanSpace ℝ (Fin d))) Pf (gmin m B) (gmin_convex m hB)
        (gmin_le m hB) ψ hψ
      rw [← hP, hTre] at hJ
      have hinner : v * (127 / 128) ≤ ⟪(x' : EuclideanSpace ℝ (Fin d)), wv⟫ := by
        have e : ⟪(x' : EuclideanSpace ℝ (Fin d)), wv⟫ = v * ⟪(x' : EuclideanSpace ℝ (Fin d)), wh⟫ := by
          rw [hwh_def, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hv0.ne', one_mul]
        rw [e]
        exact mul_le_mul_of_nonneg_left hx' hv0.le
      have hmono := gmin_mono m hB hinner
      have ht : 1 ≤ v / C := by rw [le_div_iff₀ hC]; linarith
      have hscale := gmin_scale m hB ht (C * (127 / 128))
      rw [show v / C * (C * (127 / 128)) = v * (127 / 128) by field_simp] at hscale
      have : L ≤ (v / C) * gmin m B (C * (127 / 128)) :=
        mul_le_mul_of_nonneg_left hgC (by positivity)
      linarith
    -- integrate the lower bound over the cap
    have hFint : MeasureTheory.Integrable
        (fun x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
          (star ψ ⬝ᵥ (P (x' : EuclideanSpace ℝ (Fin d)) *ᵥ ψ)).re) σ := (hPint ψ).re
    have hind : ∀ x' : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (cap wh).indicator (fun _ => L) x' ≤
          (star ψ ⬝ᵥ (P (x' : EuclideanSpace ℝ (Fin d)) *ᵥ ψ)).re := by
      intro x'
      by_cases h : x' ∈ cap wh
      · rw [Set.indicator_of_mem h]; exact hcapF x' h
      · rw [Set.indicator_of_notMem h]; exact hFnn ψ _
    have hint_le := MeasureTheory.integral_mono
      ((MeasureTheory.integrable_const L).indicator (cap_measurable wh)) hFint hind
    rw [MeasureTheory.integral_indicator_const L (cap_measurable wh), smul_eq_mul] at hint_le
    have hcapm : (1 / 12 : ℝ) ^ d ≤ σ.real (cap wh) := by
      have h1 := cap_measure (by omega) wh hwh
      rw [MeasureTheory.measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal (MeasureTheory.measure_ne_top _ _)).mp h1
    have hlow : (1 / 12 : ℝ) ^ d * L ≤ ∫ x', (star ψ ⬝ᵥ (P (x' : EuclideanSpace ℝ (Fin d)) *ᵥ ψ)).re ∂σ :=
      le_trans (mul_le_mul_of_nonneg_right hcapm hL0) hint_le
    have hαL : v / C ≤ α * ((1 / 12 : ℝ) ^ d * L) := by
      have e1 : (2 : ℝ) ^ (4 * d + 3) = 8 * (16 : ℝ) ^ d := by
        rw [pow_add, pow_mul]; norm_num; ring
      have hu2 : 0 < u ^ (2 * m) := by positivity
      have e2 : α * ((1 / 12 : ℝ) ^ d * L) = ((16 : ℝ) ^ d * (1 / 12 : ℝ) ^ d) * (v / C) := by
        simp only [α, L, e1]
        field_simp
      rw [e2, ← mul_pow]
      have : (1 : ℝ) ≤ (16 * (1 / 12)) ^ d := one_le_pow₀ (by norm_num)
      have hvC0 : 0 ≤ v / C := by positivity
      nlinarith
    rw [hquadre ψ]
    have h1 : v ≤ C * (α * ∫ x', (star ψ ⬝ᵥ (P (x' : EuclideanSpace ℝ (Fin d)) *ᵥ ψ)).re ∂σ) := by
      have h2 : v / C ≤ α * ∫ x', (star ψ ⬝ᵥ (P (x' : EuclideanSpace ℝ (Fin d)) *ᵥ ψ)).re ∂σ :=
        le_trans hαL (mul_le_mul_of_nonneg_left hlow hα0)
      rwa [div_le_iff₀ hC, mul_comm] at h2
    nlinarith
  -- homogeneity: arbitrary vectors
  have key' : ∀ ψ : ι → ℂ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
      |(star ψ ⬝ᵥ (Tx x *ᵥ ψ)).re| ≤
        C * ((star ψ ⬝ᵥ ψ).re + (star ψ ⬝ᵥ (R2 *ᵥ ψ)).re) := by
    intro ψ x hx
    set N : ℝ := ∑ i, ‖ψ i‖ ^ 2 with hNdef
    have hN : star ψ ⬝ᵥ ψ = (N : ℂ) := star_dot_self_eq ψ
    have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => sq_nonneg _
    rcases hN0.eq_or_lt with h0 | hpos
    · have hψ0 : ψ = 0 := by
        funext i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖ψ i‖)).mp h0.symm i
          (Finset.mem_univ i)
        simpa using this
      subst hψ0
      simp
    · set sc : ℝ := (Real.sqrt N)⁻¹ with hsc
      have hsq : sc ^ 2 = N⁻¹ := by
        rw [hsc, inv_pow, Real.sq_sqrt hN0]
      set φ : ι → ℂ := (sc : ℂ) • ψ with hφ
      have hφ1 : star φ ⬝ᵥ φ = 1 := by
        have := quad_smul (1 : Matrix ι ι ℂ) ψ sc
        rw [one_mulVec, one_mulVec] at this
        rw [hφ, this, hN, hsq, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
      have hk := key φ hφ1 x hx
      rw [hφ, quad_smul, quad_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hsq] at hk
      rw [hN, Complex.ofReal_re]
      have hNi : 0 < N⁻¹ := inv_pos.mpr hpos
      rw [abs_mul, abs_of_pos hNi] at hk
      have := mul_le_mul_of_nonneg_left hk hpos.le
      have e1 : N * (N⁻¹ * |(star ψ ⬝ᵥ (Tx x *ᵥ ψ)).re|) = |(star ψ ⬝ᵥ (Tx x *ᵥ ψ)).re| := by
        field_simp
      have e2 : N * (C * (1 + N⁻¹ * (star ψ ⬝ᵥ (R2 *ᵥ ψ)).re)) =
          C * (N + (star ψ ⬝ᵥ (R2 *ᵥ ψ)).re) := by
        field_simp
      linarith
  -- assemble the Loewner inequalities
  have hCR : ((C : ℂ) • (1 + R2)).IsHermitian := by
    show IsSelfAdjoint ((C : ℂ) • (1 + R2))
    rw [Complex.coe_smul]
    exact IsSelfAdjoint.smul (IsSelfAdjoint.all _) (isHermitian_one.add hR2herm)
  have hCRquad : ∀ ψ : ι → ℂ, (star ψ ⬝ᵥ (((C : ℂ) • (1 + R2)) *ᵥ ψ)).re =
      C * ((star ψ ⬝ᵥ ψ).re + (star ψ ⬝ᵥ (R2 *ᵥ ψ)).re) := by
    intro ψ
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, add_mulVec, one_mulVec,
      dotProduct_add, Complex.add_re]
  refine ⟨hR2psd, fun x hx => ⟨?_, ?_⟩⟩
  · show (Tx x - -((C : ℂ) • (1 + R2))).PosSemidef
    have hH : (Tx x - -((C : ℂ) • (1 + R2))).IsHermitian := (hT x).sub hCR.neg
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun ψ => herm_quad_nonneg hH ψ ?_⟩
    rw [sub_mulVec, neg_mulVec, dotProduct_sub, dotProduct_neg, sub_neg_eq_add, Complex.add_re,
      hCRquad]
    have := key' ψ x hx
    have := neg_abs_le (star ψ ⬝ᵥ (Tx x *ᵥ ψ)).re
    linarith
  · show ((C : ℂ) • (1 + R2) - Tx x).PosSemidef
    have hH : ((C : ℂ) • (1 + R2) - Tx x).IsHermitian := hCR.sub (hT x)
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun ψ => herm_quad_nonneg hH ψ ?_⟩
    rw [sub_mulVec, dotProduct_sub, Complex.sub_re, hCRquad]
    have := key' ψ x hx
    have := le_abs_self (star ψ ⬝ᵥ (Tx x *ᵥ ψ)).re
    linarith
