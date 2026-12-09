-- Prove2me | solution 1 for Noba2021.Bridges.stieltjesDifferenceFromNonnegativeIncrement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:56:59.652863+00:00
-- url     : https://prove2.me/submissions/f1ca85ab-4341-46b1-a5b3-5a372087aa96

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (A B : StieltjesFunction ℝ)
    (hA : ∀ t<0, A t=0) (hB : ∀ t<0, B t=0)
    (h0 : 0≤A 0-B 0)
    (hm : Monotone (fun u : ℝ≥0 => A u-B u)) :
    ∃ C : StieltjesFunction ℝ, (∀ t, C t=A t-B t) ∧ (∀ t<0,C t=0) ∧
      (∀ s t, s≤t → A t=A s → C t=C s) ∧
      (∀ t, A t=leftLim A t → C t=leftLim C t) := by
  let f (t : ℝ) := A t-B t
  have hM : Monotone f := by
    intro s t hst
    rcases lt_or_ge t 0 with ht|ht
    · simp [f,hA s (hst.trans_lt ht),hB s (hst.trans_lt ht),hA t ht,hB t ht]
    · rcases lt_or_ge s 0 with hs|hs
      · rw [show f s=0 by simp [f,hA s hs,hB s hs]]
        have H := h0.trans (hm (show (0:ℝ≥0)≤t.toNNReal from zero_le))
        simpa only [NNReal.coe_zero,Real.coe_toNNReal t ht] using H
      · have H := hm (Real.toNNReal_mono hst)
        simpa only [f,Real.coe_toNNReal s hs,Real.coe_toNNReal t ht] using H
  let C : StieltjesFunction ℝ := ⟨f,hM,fun t => (A.right_continuous t).sub (B.right_continuous t)⟩
  refine ⟨C,fun _ => rfl,fun t ht => by change f t=0; simp [f,hA t ht,hB t ht],?_,?_⟩
  · intro s t hst h
    change f t=f s
    exact le_antisymm (by dsimp [f]; linarith [B.mono hst]) (hM hst)
  · intro t h
    have H : leftLim C t=leftLim A t-leftLim B t := by
      exact tendsto_nhds_unique (C.mono.tendsto_leftLim t)
        ((A.mono.tendsto_leftLim t).sub (B.mono.tendsto_leftLim t))
    refine le_antisymm ?_ (C.mono.leftLim_le le_rfl)
    rw [H]
    change A t-B t≤leftLim A t-leftLim B t
    linarith [B.mono.leftLim_le (le_rfl : t≤t)]
