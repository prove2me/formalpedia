-- Prove2me | solution 1 for WernerTwoCopy.lemma_6_4
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T14:19:28.917597+00:00
-- url     : https://prove2.me/submissions/cc7c630c-ccaf-4474-b5e4-c5d9d68c675c

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace

namespace WernerTwoCopy

open scoped ComplexConjugate

section Sums

variable {α β : Type*} [Fintype α] [Fintype β]

lemma wt_swapAC (f : α → β → α → β → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f c b a d = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f c b a d = ∑ a, ∑ c, ∑ b, ∑ d, f c b a d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f c b a d := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, ∑ d, f c b a d := Finset.sum_congr rfl fun c _ => Finset.sum_comm

lemma wt_swapBD (f : α → β → α → β → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a d c b = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  refine Finset.sum_congr rfl fun a _ => ?_
  calc ∑ b, ∑ c, ∑ d, f a d c b = ∑ b, ∑ d, ∑ c, f a d c b :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ c, f a d c b := Finset.sum_comm
    _ = ∑ d, ∑ c, ∑ b, f a d c b := Finset.sum_congr rfl fun d _ => Finset.sum_comm

lemma wt_pairs {γ δ : Type*} [Fintype γ] [Fintype δ] (g : α → β → γ → δ → ℂ) :
    ∑ c, ∑ d, ∑ a, ∑ b, g a b c d = ∑ a, ∑ b, ∑ c, ∑ d, g a b c d := by
  calc ∑ c, ∑ d, ∑ a, ∑ b, g a b c d = ∑ c, ∑ a, ∑ d, ∑ b, g a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, g a b c d := Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ b, ∑ d, g a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ d, g a b c d := Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-- Summing the orbit of `H` under the two swaps gives four times the sum of `H`. -/
lemma wt_orbit (H : α → β → α → β → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, (H a b c d + H c b a d + H a d c b + H c d a b) =
      4 * ∑ a, ∑ b, ∑ c, ∑ d, H a b c d := by
  simp only [Finset.sum_add_distrib]
  have h1 := wt_swapAC H
  have h2 := wt_swapBD H
  have h3 : ∑ a, ∑ b, ∑ c, ∑ d, H c d a b = ∑ a, ∑ b, ∑ c, ∑ d, H a b c d :=
    (wt_swapAC (fun a b c d => H a d c b)).trans h2
  rw [h1, h2, h3]; ring

end Sums

variable {d1 d2 : ℕ}

lemma wt_nsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj']; push_cast; ring

/-- The sum-of-squares identity behind Lemma 6.4. -/
lemma wt_identity (x y : Fin d1 × Fin d2 → ℂ) :
    ((4 * (vecNormSq x * vecNormSq y + ‖star y ⬝ᵥ x‖ ^ 2 - frobSq (tr1 (outer x y)) -
        frobSq (tr2 (outer x y))) : ℝ) : ℂ) =
      ∑ a, ∑ b, ∑ c, ∑ d,
        (((‖x (a, b) * y (c, d) - x (c, b) * y (a, d) - x (a, d) * y (c, b) + x (c, d) * y (a, b)‖ ^ 2
          : ℝ)) : ℂ) := by
  set H : Fin d1 → Fin d2 → Fin d1 → Fin d2 → ℂ := fun a b c d =>
    x (a, b) * conj (x (a, b)) * (y (c, d) * conj (y (c, d))) +
      x (a, b) * conj (y (a, b)) * (conj (x (c, d)) * y (c, d)) -
      x (a, b) * conj (y (a, d)) * (conj (x (c, b)) * y (c, d)) -
      x (a, b) * conj (y (c, b)) * (conj (x (a, d)) * y (c, d)) with hH
  have hpt : ∀ a b c d,
      (((‖x (a, b) * y (c, d) - x (c, b) * y (a, d) - x (a, d) * y (c, b) + x (c, d) * y (a, b)‖ ^ 2
          : ℝ)) : ℂ) = H a b c d + H c b a d + H a d c b + H c d a b := by
    intro a b c d
    rw [wt_nsq, hH]
    simp only [map_add, map_sub, map_mul]
    ring
  simp only [hpt, wt_orbit]
  simp only [hH, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- the four pieces
  have hN : ((vecNormSq x * vecNormSq y : ℝ) : ℂ) =
      ∑ a, ∑ b, ∑ c, ∑ d, x (a, b) * conj (x (a, b)) * (y (c, d) * conj (y (c, d))) := by
    simp only [vecNormSq, Complex.ofReal_mul, Complex.ofReal_sum, wt_nsq, Fintype.sum_prod_type,
      Finset.sum_mul, Finset.mul_sum]
    exact wt_pairs (fun a b c d => x (a, b) * conj (x (a, b)) * (y (c, d) * conj (y (c, d))))
  have hI : ((‖star y ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) =
      ∑ a, ∑ b, ∑ c, ∑ d, x (a, b) * conj (y (a, b)) * (conj (x (c, d)) * y (c, d)) := by
    rw [wt_nsq]
    simp only [dotProduct, map_sum, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
      Pi.star_apply, map_mul, Complex.star_def, Complex.conj_conj]
    rw [← wt_pairs (fun a b c d => x (a, b) * conj (y (a, b)) * (conj (x (c, d)) * y (c, d)))]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hT1 : ((frobSq (tr1 (outer x y)) : ℝ) : ℂ) =
      ∑ a, ∑ b, ∑ c, ∑ d, x (a, b) * conj (y (a, d)) * (conj (x (c, b)) * y (c, d)) := by
    simp only [frobSq, tr1, outer, Complex.ofReal_sum, wt_nsq, map_sum, Finset.sum_mul,
      Finset.mul_sum, Matrix.vecMulVec_apply, Pi.star_apply, map_mul, Complex.star_def,
      Complex.conj_conj]
    calc ∑ b, ∑ d, ∑ c, ∑ a, x (a, b) * conj (y (a, d)) * (conj (x (c, b)) * y (c, d))
        = ∑ b, ∑ d, ∑ a, ∑ c, x (a, b) * conj (y (a, d)) * (conj (x (c, b)) * y (c, d)) :=
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ b, ∑ a, ∑ d, ∑ c, x (a, b) * conj (y (a, d)) * (conj (x (c, b)) * y (c, d)) :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ d, ∑ c, x (a, b) * conj (y (a, d)) * (conj (x (c, b)) * y (c, d)) :=
          Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, ∑ d, x (a, b) * conj (y (a, d)) * (conj (x (c, b)) * y (c, d)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have hT2 : ((frobSq (tr2 (outer x y)) : ℝ) : ℂ) =
      ∑ a, ∑ b, ∑ c, ∑ d, x (a, b) * conj (y (c, b)) * (conj (x (a, d)) * y (c, d)) := by
    simp only [frobSq, tr2, outer, Complex.ofReal_sum, wt_nsq, map_sum, Finset.sum_mul,
      Finset.mul_sum, Matrix.vecMulVec_apply, Pi.star_apply, map_mul, Complex.star_def,
      Complex.conj_conj]
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ∑ c, ∑ d, ∑ b, x (a, b) * conj (y (c, b)) * (conj (x (a, d)) * y (c, d))
        = ∑ c, ∑ b, ∑ d, x (a, b) * conj (y (c, b)) * (conj (x (a, d)) * y (c, d)) :=
          Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ b, ∑ c, ∑ d, x (a, b) * conj (y (c, b)) * (conj (x (a, d)) * y (c, d)) :=
          Finset.sum_comm
  rw [← hN, ← hI, ← hT1, ← hT2]
  push_cast; ring

theorem wt_lemma_6_4 (x y : Fin d1 × Fin d2 → ℂ) :
    frobSq (tr1 (outer x y)) + frobSq (tr2 (outer x y)) ≤
        vecNormSq x * vecNormSq y + ‖star y ⬝ᵥ x‖ ^ 2 ∧
      frobSq (tr1 (outer x y)) + frobSq (tr2 (outer x y)) ≤
        frobSq (outer x y) + ‖(outer x y).trace‖ ^ 2 := by
  have h4 : 0 ≤ 4 * (vecNormSq x * vecNormSq y + ‖star y ⬝ᵥ x‖ ^ 2 - frobSq (tr1 (outer x y)) -
      frobSq (tr2 (outer x y))) := by
    have := wt_identity x y
    simp only [← Complex.ofReal_sum] at this
    rw [Complex.ofReal_inj.mp this]
    positivity
  have h1 : frobSq (tr1 (outer x y)) + frobSq (tr2 (outer x y)) ≤
      vecNormSq x * vecNormSq y + ‖star y ⬝ᵥ x‖ ^ 2 := by linarith
  refine ⟨h1, ?_⟩
  have hF : frobSq (outer x y) = vecNormSq x * vecNormSq y := by
    simp only [frobSq, outer, vecNormSq, Matrix.vecMulVec_apply, Pi.star_apply, norm_mul,
      norm_star, mul_pow, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hT : ‖(outer x y).trace‖ = ‖star y ⬝ᵥ x‖ := by
    simp only [Matrix.trace, outer, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply]
    simp_rw [mul_comm (x _)]
  rw [hF, hT]; exact h1

end WernerTwoCopy

theorem solution (d1 d2 : ℕ) (x y : Fin d1 × Fin d2 → ℂ) :
    WernerTwoCopy.frobSq (WernerTwoCopy.tr1 (WernerTwoCopy.outer x y)) +
        WernerTwoCopy.frobSq (WernerTwoCopy.tr2 (WernerTwoCopy.outer x y)) ≤
      WernerTwoCopy.vecNormSq x * WernerTwoCopy.vecNormSq y + ‖star y ⬝ᵥ x‖ ^ 2 ∧
    WernerTwoCopy.frobSq (WernerTwoCopy.tr1 (WernerTwoCopy.outer x y)) +
        WernerTwoCopy.frobSq (WernerTwoCopy.tr2 (WernerTwoCopy.outer x y)) ≤
      WernerTwoCopy.frobSq (WernerTwoCopy.outer x y) + ‖(WernerTwoCopy.outer x y).trace‖ ^ 2 :=
  WernerTwoCopy.wt_lemma_6_4 x y
