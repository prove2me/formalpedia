-- Prove2me | solution 1 for SpherePackingBeyond.D4_isUnitPacking
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T13:14:02.749335+00:00
-- url     : https://prove2.me/submissions/fcc0e250-4e92-47af-9300-567d76b35ead

import Definitions.hex_2c.hex_ad.Def_SpherePackingBeyond_D4
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators

private theorem even_square_sum (w : Fin 4 → ℤ) (h : Even (∑ i, w i)) :
    (2 : ℤ) ∣ ∑ i, w i ^ 2 := by
  have mod_two : ∀ z : ZMod 2, z ^ 2 = z := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  have he : ((∑ i, w i : ℤ) : ZMod 2) = 0 := by
    obtain ⟨k, hk⟩ := h
    rw [hk, Int.cast_add, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  simpa only [Int.cast_sum, Int.cast_pow, mod_two] using he

theorem solution : IsUnitPacking SpherePackingBeyond.D4centers := by
  rintro x ⟨u, hu, heu⟩ y ⟨v, hv, hev⟩ hxy
  let w (i : Fin 4) := u i - v i
  have hsum : Even (∑ i, w i) := by
    simpa only [w, Finset.sum_sub_distrib] using heu.sub hev
  have hw : ∃ i : Fin 4, w i ≠ 0 := by
    by_contra! hall
    apply hxy
    ext i
    change x i = y i
    rw [hu i, hv i, sub_eq_zero.mp (hall i)]
  obtain ⟨i, hi⟩ := hw
  have hi_pos : 0 < w i ^ 2 := sq_pos_of_ne_zero hi
  have hpos : 0 < ∑ j, w j ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg (w j)) ⟨i, Finset.mem_univ _, hi_pos⟩
  have htwo : 2 ≤ ∑ j, w j ^ 2 := by
    obtain ⟨k, hk⟩ := even_square_sum w hsum
    omega
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdist : dist x y ^ 2 = 2 * ∑ j, (w j : ℝ) ^ 2 := by
    rw [PiLp.dist_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.dist_eq, sq_abs, hu j, hv j, show (w j : ℝ) = (u j : ℝ) - (v j : ℝ) by simp [w],
      ← mul_sub, mul_pow, hsqrt]
  have htwo' : (2 : ℝ) ≤ ∑ j, (w j : ℝ) ^ 2 := by exact_mod_cast htwo
  nlinarith [dist_nonneg (x := x) (y := y)]
