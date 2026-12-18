-- Prove2me | solution 1 for AutobidInapprox.corollary_3_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:13:15.881531+00:00
-- url     : https://prove2.me/submissions/39abb225-f845-4368-a47a-e09bfdbdcfe1

import Mathlib
import Definitions.hex_63.hex_4f.Def_AutobidInapprox_Problems
import Theorems.hex_24.hex_4d.Thm_AutobidInapprox_revenue_gap_linear

noncomputable section
open Classical

namespace AutobidInapprox.Red

theorem hard_mono (valid : Code → Prop) (obj : Objective) (ρ1 ρ2 : Code → ℝ)
    (h : EqApproxHard valid obj ρ1)
    (hle : ∀ c, valid c → ∀ m x, c.inst.IsEquilibrium m x → 0 < obj.eval c.inst m x →
      max 1 (ρ2 c) ≤ max 1 (ρ1 c)) :
    EqApproxHard valid obj ρ2 := by
  obtain ⟨s, hs, H⟩ := h
  refine ⟨s, hs, ?_⟩
  intro Sym _ _ L hL
  obtain ⟨f, hf, hfL⟩ := H Sym L hL
  refine ⟨f, hf, fun x => ⟨fun hx => ?_, fun hx => (hfL x).2 hx⟩⟩
  obtain ⟨c, hc, hw, m, y, he, hr⟩ := (hfL x).1 hx
  refine ⟨c, hc, hw, m, y, he, le_trans ?_ hr⟩
  have hpos : 0 < obj.eval c.inst m y :=
    lt_of_lt_of_le (mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) hs) hr
  exact mul_le_mul_of_nonneg_right (hle c hc m y he hpos) hs.le

theorem nk_pos (c : Code) (hc : c.Valid) (m : Fin c.n → ℝ) (x : Fin c.n → Fin c.k → ℝ)
    (h : 0 < Objective.revenue.eval c.inst m x) : (1 : ℝ) ≤ (c.n : ℝ) * c.k := by
  have hk : 1 ≤ c.k := by
    by_contra hk
    have hf : ∀ j : Fin c.k, False := fun j => by have := j.isLt; omega
    have h0 : Objective.revenue.eval c.inst m x = 0 := by
      show c.inst.revenue m x = 0
      unfold Instance.revenue
      exact Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => (hf j).elim))
    linarith
  have hn : (1 : ℝ) ≤ c.n := by exact_mod_cast hc.1
  have hk' : (1 : ℝ) ≤ c.k := by exact_mod_cast hk
  nlinarith

end AutobidInapprox.Red


open AutobidInapprox

theorem solution :
    ∃ c : ℝ, 0 < c ∧
      EqApproxHard Code.Valid .revenue (fun code => Real.log ((code.n : ℝ) * code.k) ^ c) := by
  refine ⟨1, one_pos, ?_⟩
  refine Red.hard_mono _ _ _ _ (revenue_gap_linear 1 le_rfl) (fun c hc m x _ hpos => ?_)
  have h := Red.nk_pos c hc m x hpos
  refine max_le_max le_rfl ?_
  show Real.log ((c.n : ℝ) * c.k) ^ (1 : ℝ) ≤ 1 * ((c.n : ℝ) * c.k)
  rw [Real.rpow_one, one_mul]
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (c.n : ℝ) * c.k by linarith)
  linarith
