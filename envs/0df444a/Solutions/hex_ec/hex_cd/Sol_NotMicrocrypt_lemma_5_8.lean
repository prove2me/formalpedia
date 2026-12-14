-- Prove2me | solution 1 for NotMicrocrypt.lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:32:09.823716+00:00
-- url     : https://prove2.me/submissions/1bd3674c-31b8-4d2e-b5d4-0b604deedaf3

import Mathlib
import Definitions.hex_21.hex_86.Def_NotMicrocrypt_SwapMeas

open scoped BigOperators Matrix ComplexOrder ComplexConjugate
open NotMicrocrypt

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

private def liftPair (u : X × X → ℂ) (i : Bool × X × X) : ℂ := u i.2

private lemma pure_swap (u : X × X → ℂ) (a s : Bool) (x y : X) :
    swapLaw (proj u) (a,s,x,y) =
      ‖star (swapMeasVec a s x y) ⬝ᵥ (cswap *ᵥ liftPair u)‖ ^ 2 / 4 := by
  have hi : swapInput (proj u) = (1/2 : ℂ) •
      Matrix.vecMulVec (liftPair u) (star (liftPair u)) := by
    ext i j : 1
    rfl
  unfold swapLaw
  dsimp only
  rw [hi, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec, Matrix.smul_mulVec, dotProduct_smul, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMulVec, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    Matrix.star_dotProduct (cswap *ᵥ liftPair u), Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  simp [Complex.mul_re, -Complex.ofReal_pow]
  ring

private lemma swap_action (u : X × X → ℂ) (b : Bool) (x y : X) :
    (cswap *ᵥ liftPair u) (b,x,y) = if b then u (y,x) else u (x,y) := by
  cases b <;>
    simp [Matrix.mulVec, dotProduct, cswap, liftPair, Fintype.sum_prod_type,
      ite_mul, ite_and, Finset.sum_ite_irrel]

private def phase (a : Bool) := Complex.exp ((alphaOf a : ℂ) * Complex.I)

private lemma amplitude (u : X × X → ℂ) (a s : Bool) (x y : X) :
    star (swapMeasVec a s x y) ⬝ᵥ (cswap *ᵥ liftPair u) =
      (u (x,y) + conj ((sigmaOf s : ℂ) * phase a) * u (y,x)) / (Real.sqrt 2 : ℂ) := by
  simp [dotProduct, Fintype.sum_prod_type, swapMeasVec, swap_action,
    phase, apply_ite (starRingEnd ℂ), ite_mul, ite_and, Finset.sum_ite_irrel]
  ring

private lemma law_norm (ψ : X → ℂ) (a s : Bool) (x y : X) :
    R ψ (basisDist ψ) (a,s,x,y) =
      ‖ψ x * (‖ψ y‖ : ℂ) + conj ((sigmaOf s : ℂ) * phase a) * (ψ y * (‖ψ x‖ : ℂ))‖ ^ 2 / 8 := by
  rw [R, pure_swap, amplitude, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [tensorVec, qsample, basisDist, Real.sqrt_sq (norm_nonneg _)]
  ring

private def coord (a : Bool) (z : ℂ) : ℝ := if a then -z.im else z.re

private lemma phase_coord (a : Bool) (z : ℂ) : (phase a * z).re = coord a z := by
  cases a <;> simp [phase, alphaOf, coord, Complex.exp_pi_div_two_mul_I]

private lemma expand_norm (z w : ℂ) (a s : Bool) :
    ‖z * (‖w‖ : ℂ) + conj ((sigmaOf s : ℂ) * phase a) * (w * (‖z‖ : ℂ))‖ ^ 2 / 8 =
      (‖z * conj w‖ ^ 2 + sigmaOf s * ‖z * conj w‖ * coord a (z * conj w)) / 4 := by
  have hs : ‖(sigmaOf s : ℂ)‖ = 1 := by cases s <;> simp [sigmaOf]
  have ha : ‖phase a‖ = 1 := by simp [phase, Complex.norm_exp]
  have hc : z * (‖w‖ : ℂ) * conj (conj ((sigmaOf s : ℂ) * phase a) * (w * (‖z‖ : ℂ))) =
      ((sigmaOf s * (‖z‖ * ‖w‖) : ℝ) : ℂ) * (phase a * (z * conj w)) := by
    simp only [map_mul, starRingEnd_self_apply, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [Complex.sq_norm, Complex.normSq_add, hc, Complex.re_ofReal_mul, phase_coord,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_norm, hs, ha]
  ring

private def roots (ψ : X → ℂ) (x y : X) (a s : Bool) :=
  Real.sqrt (R ψ (basisDist ψ) (a,s,x,y))

private def entry (ψ : X → ℂ) (x y : X) := ψ x * conj (ψ y)

private lemma roots_sq (ψ : X → ℂ) (x y : X) (a s : Bool) :
    roots ψ x y a s ^ 2 = (‖entry ψ x y‖ ^ 2 +
      sigmaOf s * ‖entry ψ x y‖ * coord a (entry ψ x y)) / 4 := by
  rw [roots, law_norm, Real.sq_sqrt (by positivity), expand_norm]
  rfl

private lemma sign_bound (x y p q A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : x ^ 2 + y ^ 2 = A ^ 2 / 2) (hp : p ^ 2 + q ^ 2 = B ^ 2 / 2) :
    (2 * (x ^ 2 - y ^ 2) - 2 * (p ^ 2 - q ^ 2)) ^ 2 ≤
      2 * (A + B) ^ 2 * ((x - p) ^ 2 + (y - q) ^ 2) := by
  have hd : 2 * (x*p + y*q) ≤ A * B := by
    apply le_of_sq_le_sq _ (mul_nonneg ha hb)
    calc
      _ ≤ 4 * (x ^ 2 + y ^ 2) * (p ^ 2 + q ^ 2) := by
        linear_combination 4 * sq_nonneg (x*q - y*p)
      _ = _ := by rw [hx, hp]; ring
  have hs : 4 * ((x+p)^2 + (y+q)^2) ≤ 2 * (A+B)^2 := by
    linear_combination 4 * hx + 4 * hp + 4 * hd
  calc
    _ ≤ 4 * ((x+p)^2 + (y+q)^2) * ((x-p)^2 + (y-q)^2) := by
      linear_combination 4 * sq_nonneg ((x+p)*(y-q) + (y+q)*(x-p))
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)

private lemma moments (ψ : X → ℂ) (x y : X) (a : Bool) :
    roots ψ x y a false ^ 2 + roots ψ x y a true ^ 2 = ‖entry ψ x y‖ ^ 2 / 2 ∧
    2 * (roots ψ x y a false ^ 2 - roots ψ x y a true ^ 2) =
      ‖entry ψ x y‖ * coord a (entry ψ x y) := by
  simp only [roots_sq, sigmaOf, Bool.false_eq_true, if_false, if_true]
  constructor <;> ring

private lemma angle_bound (ψ ϕ : X → ℂ) (x y : X) (a : Bool) :
    (‖entry ψ x y‖ * coord a (entry ψ x y) - ‖entry ϕ x y‖ * coord a (entry ϕ x y)) ^ 2 ≤
      2 * (‖entry ψ x y‖ + ‖entry ϕ x y‖) ^ 2 *
        ∑ s, (roots ψ x y a s - roots ϕ x y a s) ^ 2 := by
  obtain ⟨h, h'⟩ := moments ψ x y a
  obtain ⟨k, k'⟩ := moments ϕ x y a
  rw [← h', ← k', Fintype.sum_bool, add_comm (_ ^ 2) (_ ^ 2)]
  exact sign_bound _ _ _ _ _ _ (norm_nonneg _) (norm_nonneg _) h k

private lemma radial_bound (z w : ℂ) :
    (‖z‖ + ‖w‖) ^ 2 * ‖z - w‖ ^ 2 ≤
      4 * ∑ a, (‖z‖ * coord a z - ‖w‖ * coord a w) ^ 2 := by
  have hn (u : ℂ) : u.re ^ 2 + u.im ^ 2 = ‖u‖ ^ 2 := by
    linarith only [Complex.sq_norm_sub_sq_re u]
  rw [← hn (z-w), Complex.sub_re, Complex.sub_im, Fintype.sum_bool]
  simp only [coord, Bool.false_eq_true, if_false, if_true]
  have he : 0 ≤ (‖z‖ - ‖w‖)^2 *
      (2 * (‖z‖ + ‖w‖)^2 + (z.re + w.re)^2 + (z.im + w.im)^2) := by positivity
  linear_combination he + 2 * (‖z‖^2 - ‖w‖^2) * (hn w - hn z)

private lemma pair_bound (ψ ϕ : X → ℂ) (x y : X) :
    ‖entry ψ x y - entry ϕ x y‖ ^ 2 / 8 ≤
      ∑ a, ∑ s, (roots ψ x y a s - roots ϕ x y a s) ^ 2 := by
  by_cases h : entry ψ x y = 0 ∧ entry ϕ x y = 0
  · rw [h.1, h.2, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div]
    positivity
  have hp : 0 < ‖entry ψ x y‖ + ‖entry ϕ x y‖ := by
    by_cases hz : entry ψ x y = 0
    · exact add_pos_of_nonneg_of_pos (norm_nonneg _)
        (norm_pos_iff.mpr (fun hw => h ⟨hz, hw⟩))
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hz) (norm_nonneg _)
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun a _ => angle_bound ψ ϕ x y a)
  rw [← Finset.mul_sum] at hb
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  linear_combination (radial_bound (entry ψ x y) (entry ϕ x y)) / 8 + hb / 2

omit [DecidableEq X]

private lemma sum_entries_sq (ψ : X → ℂ) (hψ : IsUnitVec ψ) :
    ∑ x, ∑ y, ‖entry ψ x y‖ ^ 2 = 1 := by
  unfold IsUnitVec at hψ
  simp only [entry, norm_mul, Complex.norm_conj, mul_pow, ← Finset.mul_sum, hψ, mul_one]

private lemma sum_cross (ψ ϕ : X → ℂ) :
    ∑ x, ∑ y, (entry ψ x y * conj (entry ϕ x y)).re = ‖inner ϕ ψ‖ ^ 2 := by
  have h : ∑ x, ∑ y, entry ψ x y * conj (entry ϕ x y) =
      inner ϕ ψ * conj (inner ϕ ψ) := by
    rw [NotMicrocrypt.inner, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [entry, Complex.star_def, map_mul, starRingEnd_self_apply]
    ring
  simpa only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    using congrArg Complex.re h

private lemma sum_pairs (ψ ϕ : X → ℂ) (hψ : IsUnitVec ψ) (hϕ : IsUnitVec ϕ) :
    ∑ x, ∑ y, ‖entry ψ x y - entry ϕ x y‖ ^ 2 / 8 = (1 - ‖inner ϕ ψ‖ ^ 2) / 4 := by
  simp_rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq]
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_entries_sq ψ hψ, sum_entries_sq ϕ hϕ, sum_cross]
  ring

theorem solution {X : Type} [Fintype X] [DecidableEq X] (ψ ϕ : X → ℂ)
    (hψ : IsUnitVec ψ) (hϕ : IsUnitVec ϕ) :
    hell (R ψ (basisDist ψ)) (R ϕ (basisDist ϕ)) ^ 2 ≥ (1 - ‖inner ϕ ψ‖ ^ 2) / 4 := by
  rw [hell, Real.sq_sqrt (by positivity), ← sum_pairs ψ ϕ hψ hϕ]
  refine le_trans (Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun y _ => pair_bound ψ ϕ x y) ?_
  simp only [roots, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib, le_refl]
