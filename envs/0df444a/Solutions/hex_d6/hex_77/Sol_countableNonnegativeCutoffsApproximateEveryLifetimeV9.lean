-- Prove2me | solution 1 for countableNonnegativeCutoffsApproximateEveryLifetimeV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T12:02:16.304266+00:00
-- url     : https://prove2.me/submissions/5fe0eed9-dd6a-4457-886c-6ef96e05dadc

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.Algebra.Order.Archimedean.Basic
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution :
    ∃ v : Nat → NNReal, ∀ a : NNReal, ∀ l : WithTop NNReal, (a : WithTop NNReal) < l →
      ∃ k : Nat, a ≤ v k ∧ (v k : WithTop NNReal) < l := by
  obtain ⟨f,hf⟩ := exists_surjective_nat ℚ
  let v (n : Nat) := ((f n : ℚ) : ℝ).toNNReal
  refine ⟨v,?_⟩
  intro a l ha
  by_cases h : l = ⊤
  · obtain ⟨x,hx,_⟩ := exists_rat_btwn (lt_add_one (a : ℝ))
    obtain ⟨n,rfl⟩ := hf x
    exact ⟨n,(Real.lt_toNNReal_iff_coe_lt.mpr hx).le,by rw [h]; exact WithTop.coe_lt_top _⟩
  · obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp h
    have hab : a < b := WithTop.coe_lt_coe.mp (ha.trans_eq hb.symm)
    obtain ⟨x,hx,hy⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr hab)
    obtain ⟨n,rfl⟩ := hf x
    refine ⟨n,(Real.lt_toNNReal_iff_coe_lt.mpr hx).le,?_⟩
    rw [← hb,WithTop.coe_lt_coe]
    have hx0 := (NNReal.coe_nonneg a).trans hx.le
    exact NNReal.coe_lt_coe.mp (by simpa [v,Real.coe_toNNReal _ hx0] using hy)
