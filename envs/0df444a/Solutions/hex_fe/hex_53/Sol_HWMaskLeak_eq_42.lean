-- Prove2me | solution 1 for HWMaskLeak.eq_42
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:32:34.671471+00:00
-- url     : https://prove2.me/submissions/158c9640-8e49-4c0c-ab8a-42ec85dec9d0

import Mathlib
import Definitions.hex_3b.hex_69.Def_HWMaskLeak_maskSumDistBin
import Definitions.hex_a9.hex_e0.Def_HWMaskLeak_energyBin

/-
Eq. (42): `2 * maskSumDistBin n N m ≤ energyBin n N m`.

The inequality holds for each `w` separately.  For a finite set `T` of elements of `ZMod N` and
coefficients `c : ZMod N → ℂ`, put `g s = ∑ t ∈ T, e_N(s t) * c t`.  Then

* `parseval`: `∑ s, ‖g s‖ ^ 2 = N * ∑ t ∈ T, ‖c t‖ ^ 2`, by orthogonality of the characters;
* `avg_norm_le_sqrt`: `(1 / N) * ∑ s, ‖g s‖ ≤ √(∑ t ∈ T, ‖c t‖ ^ 2)`, by Cauchy–Schwarz and
  Parseval.

The theorem is the second fact for `T = {t | t ≠ 0}` and `c t = ∏ j, fullRangeHat n N (w j) t`,
summed over `w`.
-/

open HWMaskLeak

namespace HWMaskLeakEq42

/-- Orthogonality of the standard additive characters of `ZMod N`:
`∑ₛ e_N(s b)` equals `N` if `b = 0` and `0` otherwise. -/
private theorem sum_stdAddChar_mul (N : ℕ) [NeZero N] (b : ZMod N) :
    ∑ s : ZMod N, ZMod.stdAddChar (s * b) = if b = 0 then (N : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar N), ZMod.card, Nat.cast_ite,
    Nat.cast_zero]

/-- The cross term: `e_N(s t) a · conj (e_N(s t') b) = e_N(s (t - t')) · (a · conj b)`. -/
private theorem cross_term (N : ℕ) [NeZero N] (s t t' : ZMod N) (a b : ℂ) :
    (ZMod.stdAddChar (s * t) * a) * (starRingEnd ℂ) (ZMod.stdAddChar (s * t') * b)
      = ZMod.stdAddChar (s * (t - t')) * (a * (starRingEnd ℂ) b) := by
  rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj, mul_sub, sub_eq_add_neg,
    AddChar.map_add_eq_mul]
  ring

/-- Parseval's identity on `ZMod N` for a trigonometric sum with frequencies in a finite set `T`:
`∑ₛ |∑_{t ∈ T} e_N(s t) c(t)|² = N · ∑_{t ∈ T} |c(t)|²`. -/
private theorem parseval (N : ℕ) [NeZero N] (T : Finset (ZMod N)) (c : ZMod N → ℂ) :
    ∑ s : ZMod N, ‖∑ t ∈ T, ZMod.stdAddChar (s * t) * c t‖ ^ 2
      = (N : ℝ) * ∑ t ∈ T, ‖c t‖ ^ 2 := by
  -- expand `|g(s)|² = g(s) · conj (g(s))` as a double sum over `T × T`
  have key : ∀ s : ZMod N,
      ((‖∑ t ∈ T, ZMod.stdAddChar (s * t) * c t‖ : ℝ) : ℂ) ^ 2
        = ∑ t ∈ T, ∑ t' ∈ T,
            ZMod.stdAddChar (s * (t - t')) * (c t * (starRingEnd ℂ) (c t')) := by
    intro s
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun t' _ => cross_term N s t t' (c t) (c t')
  -- the identity, stated in `ℂ`
  have hC : ∑ s : ZMod N, ((‖∑ t ∈ T, ZMod.stdAddChar (s * t) * c t‖ : ℝ) : ℂ) ^ 2
      = (N : ℂ) * ∑ t ∈ T, ((‖c t‖ : ℝ) : ℂ) ^ 2 := by
    calc ∑ s : ZMod N, ((‖∑ t ∈ T, ZMod.stdAddChar (s * t) * c t‖ : ℝ) : ℂ) ^ 2
        = ∑ s : ZMod N, ∑ t ∈ T, ∑ t' ∈ T,
            ZMod.stdAddChar (s * (t - t')) * (c t * (starRingEnd ℂ) (c t')) :=
          Finset.sum_congr rfl fun s _ => key s
      _ = ∑ t ∈ T, ∑ t' ∈ T, ∑ s : ZMod N,
            ZMod.stdAddChar (s * (t - t')) * (c t * (starRingEnd ℂ) (c t')) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
      _ = ∑ t ∈ T, ∑ t' ∈ T,
            (if t - t' = 0 then (N : ℂ) else 0) * (c t * (starRingEnd ℂ) (c t')) := by
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
          rw [← Finset.sum_mul, sum_stdAddChar_mul]
      _ = ∑ t ∈ T, (N : ℂ) * (c t * (starRingEnd ℂ) (c t)) := by
          -- only the diagonal term `t' = t` survives
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.sum_eq_single t]
          · rw [sub_self, if_pos rfl]
          · intro t' _ hne
            rw [if_neg (sub_ne_zero.mpr (Ne.symm hne)), zero_mul]
          · intro h
            exact absurd ht h
      _ = (N : ℂ) * ∑ t ∈ T, ((‖c t‖ : ℝ) : ℂ) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by rw [Complex.mul_conj']
  exact_mod_cast hC

/-- The termwise bound, valid for every finite set `T` of frequencies and all coefficients `c`:
Cauchy–Schwarz followed by Parseval. -/
private theorem avg_norm_le_sqrt (N : ℕ) [NeZero N] (T : Finset (ZMod N)) (c : ZMod N → ℂ) :
    (1 / (N : ℝ)) * ∑ s : ZMod N, ‖∑ t ∈ T, ZMod.stdAddChar (s * t) * c t‖
      ≤ Real.sqrt (∑ t ∈ T, ‖c t‖ ^ 2) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hE0 : (0 : ℝ) ≤ ∑ t ∈ T, ‖c t‖ ^ 2 :=
    Finset.sum_nonneg fun t _ => sq_nonneg ‖c t‖
  -- Cauchy–Schwarz over the `N` points of `ZMod N`, then Parseval
  have hCS : (∑ s : ZMod N, ‖∑ t ∈ T, ZMod.stdAddChar (s * t) * c t‖) ^ 2
      ≤ ((N : ℝ) * Real.sqrt (∑ t ∈ T, ‖c t‖ ^ 2)) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod N)))
      (f := fun s : ZMod N => ‖∑ t ∈ T, ZMod.stdAddChar (s * t) * c t‖)
    rw [parseval, Finset.card_univ, ZMod.card] at h
    have hring : ((N : ℝ) * Real.sqrt (∑ t ∈ T, ‖c t‖ ^ 2)) ^ 2
        = (N : ℝ) * ((N : ℝ) * ∑ t ∈ T, ‖c t‖ ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hE0, sq, mul_assoc]
    rw [hring]
    exact h
  -- remove the squares and divide by `N`
  have hle : ∑ s : ZMod N, ‖∑ t ∈ T, ZMod.stdAddChar (s * t) * c t‖
      ≤ (N : ℝ) * Real.sqrt (∑ t ∈ T, ‖c t‖ ^ 2) :=
    le_of_sq_le_sq hCS (mul_nonneg hN.le (Real.sqrt_nonneg _))
  rw [one_div, inv_mul_le_iff₀ hN]
  exact hle

end HWMaskLeakEq42

theorem solution (n N : ℕ) [NeZero N] (m : ℕ) (hm : 1 ≤ m) :
    2 * maskSumDistBin n N m ≤ energyBin n N m := by
  -- the hypothesis `1 ≤ m` is not needed for the argument
  have _ := hm
  unfold maskSumDistBin energyBin
  -- the factor `2` cancels the `1 / 2` in the definition of `maskSumDistBin`
  rw [← mul_assoc, mul_one_div_cancel (two_ne_zero' ℝ), one_mul]
  -- compare the two sums over `w` term by term
  refine Finset.sum_le_sum fun w _ => ?_
  have h := HWMaskLeakEq42.avg_norm_le_sqrt N (Finset.univ.filter (fun t : ZMod N => t ≠ 0))
    (fun t => ∏ j, fullRangeHat n N (w j) t)
  -- `‖∏ j, z j‖ ^ 2 = ∏ j, ‖z j‖ ^ 2`
  simp only [norm_prod, ← Finset.prod_pow] at h
  exact h
