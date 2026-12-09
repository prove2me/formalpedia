-- Prove2me | solution 1 for Noba2021.Bridges.discountedRenewalLocallyFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:19:59.003903+00:00
-- url     : https://prove2.me/submissions/fa9e824c-e943-4614-9c7c-8ebe9e9347c3

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (T : ℕ → WithTop ℝ≥0) (hT : Monotone T) (q : ℝ) (hq : 0 ≤ q)
    (hfin : (∑' n, ENNReal.ofReal (disc q (T n))) < ⊤) :
    ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N, (t:WithTop ℝ≥0) < T n := by
  intro t
  suffices H : ∃ n, (t:WithTop ℝ≥0) < T n by
    obtain ⟨N,hN⟩ := H
    exact ⟨N,fun n hn => hN.trans_le (hT hn)⟩
  by_contra! h
  let c := ENNReal.ofReal (disc q (t:WithTop ℝ≥0))
  have hc : c ≠ 0 := by
    unfold c
    simp only [disc,WithTop.coe_ne_top,if_false,WithTop.untopD_coe]
    exact fun h => (Real.exp_pos _).not_ge (ENNReal.ofReal_eq_zero.mp h)
  have hd := (Noba2021.Bridges.discountedTwoExitOrder q hq).1
  have H := ENNReal.tsum_le_tsum (fun n : ℕ => ENNReal.ofReal_le_ofReal (hd (h n)))
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hc] at H
  exact hfin.not_ge H
