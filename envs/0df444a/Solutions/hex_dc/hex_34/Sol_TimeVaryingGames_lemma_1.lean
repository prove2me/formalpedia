-- Prove2me | solution 1 for TimeVaryingGames.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T02:37:45.479279+00:00
-- url     : https://prove2.me/submissions/7dbbc4a6-85ed-4113-bf8a-ad41e01b447e

import Mathlib
import Definitions.hex_d9.hex_de.Def_TimeVaryingGames_Weights

open TimeVaryingGames

theorem solution {ι : Type*} [Fintype ι] [Nonempty ι] (γ : ι → ℕ → ℝ)
    (hγ : ∀ i t, 0 < γ i t) (hS1 : ∀ i, ¬ Summable (γ i))
    (lam : ι → ι → ℝ) (hlam : ∀ i j, 0 < lam i j)
    (hS2 : ∀ i j, Summable fun t => |γ i t - lam i j * γ j t|) :
    ∀ i j, lam i j = speed lam i / speed lam j := by
  have uniq : ∀ i j (c : ℝ), Summable (fun t => |γ i t - c * γ j t|) → c = lam i j := by
    intro i j c hc
    by_contra hne
    have hs : Summable fun t => |c - lam i j| * γ j t := by
      refine Summable.of_nonneg_of_le (fun t => mul_nonneg (abs_nonneg _) (hγ j t).le)
        (fun t => ?_) ((hS2 i j).add hc)
      have e : |c - lam i j| * γ j t =
          |(γ i t - lam i j * γ j t) - (γ i t - c * γ j t)| := by
        rw [← abs_of_pos (hγ j t), ← abs_mul, abs_of_pos (hγ j t)]
        congr 1
        ring
      rw [e]
      exact abs_sub _ _
    have hne' : |c - lam i j| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
    exact hS1 j ((summable_mul_left_iff hne').mp hs)
  have comp : ∀ i j k, lam i j * lam j k = lam i k := by
    intro i j k
    apply uniq
    refine Summable.of_nonneg_of_le (fun t => abs_nonneg _) (fun t => ?_)
      ((hS2 i j).add ((hS2 j k).mul_left (lam i j)))
    have e : γ i t - lam i j * lam j k * γ k t =
        (γ i t - lam i j * γ j t) + lam i j * (γ j t - lam j k * γ k t) := by ring
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_of_pos (hlam i j)]
  intro i j
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hPj : 0 < ∏ k, lam j k := Finset.prod_pos fun k _ => hlam j k
  have hsj : 0 < speed lam j := Real.rpow_pos_of_pos hPj _
  have hprod : ∏ k, lam i k = lam i j ^ Fintype.card ι * ∏ k, lam j k := by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => (comp i j k).symm
  have hsi : speed lam i = lam i j * speed lam j := by
    unfold speed
    rw [hprod, Real.mul_rpow (pow_nonneg (hlam i j).le _) hPj.le, ← Real.rpow_natCast,
      ← Real.rpow_mul (hlam i j).le, mul_one_div_cancel hn.ne', Real.rpow_one]
  rw [hsi, mul_div_assoc, div_self hsj.ne', mul_one]
