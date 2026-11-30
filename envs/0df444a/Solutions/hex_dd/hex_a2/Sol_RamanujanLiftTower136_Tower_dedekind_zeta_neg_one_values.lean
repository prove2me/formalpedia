-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.dedekind_zeta_neg_one_values
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:11:30.591518+00:00
-- url     : https://prove2.me/submissions/53dc4dd4-a79b-4dab-9215-07feb619fe96

import Mathlib

open Complex HurwitzZeta

namespace RamanujanLiftTower136.Tower

lemma lv_hz (j : ℕ) (hj : j < 17) :
    hurwitzZeta (ZMod.toAddCircle (j : ZMod 17)) (-1) =
      -1 / 2 * (((j : ℂ) / 17) ^ 2 - (j : ℂ) / 17 + 1 / 6) := by
  rw [ZMod.toAddCircle_natCast, show ((17 : ℕ) : ℝ) = 17 by norm_num]
  have hx : ((j : ℝ) / 17) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one (by norm_num)]; exact_mod_cast hj.le
  have := hurwitzZeta_neg_nat (k := 1) one_ne_zero hx
  push_cast at this
  rw [this]
  simp [Polynomial.bernoulli, Finset.sum_range_succ, bernoulli_one]
  ring

theorem lv_chi_sq : (∑ a ∈ Finset.range 17, jacobiSym a 17 * (a : ℤ) ^ 2) = 136 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [jacobiSym]

theorem lv_L : ZMod.LFunction (fun a : ZMod 17 => ((jacobiSym a.val 17 : ℤ) : ℂ)) (-1) = -4 := by
  rw [ZMod.LFunction]
  have hs : (∑ j : ZMod 17, ((jacobiSym j.val 17 : ℤ) : ℂ) * hurwitzZeta (ZMod.toAddCircle j) (-1)) =
      ∑ j ∈ Finset.range 17, ((jacobiSym j 17 : ℤ) : ℂ) *
        (-1 / 2 * (((j : ℂ) / 17) ^ 2 - (j : ℂ) / 17 + 1 / 6)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val < 17 := ZMod.val_lt j
    have h2 := lv_hz j.val hj
    rw [ZMod.natCast_zmod_val] at h2
    rw [h2]
    rfl
  rw [hs]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [jacobiSym]

theorem lv_zeta : riemannZeta (-1) = -1 / 12 := by
  have := riemannZeta_neg_nat_eq_bernoulli 1
  norm_num [bernoulli, bernoulli'] at this ⊢
  exact this

end RamanujanLiftTower136.Tower

open RamanujanLiftTower136.Tower in
theorem solution :
    (∑ a ∈ Finset.range 17, jacobiSym a 17 * (a : ℤ) ^ 2) = 136 ∧
    ZMod.LFunction (fun a : ZMod 17 => ((jacobiSym a.val 17 : ℤ) : ℂ)) (-1) = -4 ∧
    riemannZeta (-1) * ZMod.LFunction (fun a : ZMod 17 => ((jacobiSym a.val 17 : ℤ) : ℂ)) (-1)
      = 1 / 3 := by
  refine ⟨lv_chi_sq, lv_L, ?_⟩
  rw [lv_zeta, lv_L]; norm_num
