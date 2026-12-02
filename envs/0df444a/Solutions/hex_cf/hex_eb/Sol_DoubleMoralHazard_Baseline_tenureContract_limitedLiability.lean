-- Prove2me | solution 1 for DoubleMoralHazard.Baseline.tenureContract_limitedLiability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:50:16.468711+00:00
-- url     : https://prove2.me/submissions/44e1f7f8-0d7d-451d-bedb-827acb18d36b

import Mathlib
import Definitions.hex_7d.hex_59.Def_DoubleMoralHazard_Baseline_Params
import Definitions.hex_69.hex_60.Def_DoubleMoralHazard_Baseline_Arrivals
import Definitions.hex_c8.hex_25.Def_DoubleMoralHazard_Baseline_Contracts
import Definitions.hex_ba.hex_85.Def_DoubleMoralHazard_Baseline_TenureContracts

namespace DoubleMoralHazard.Baseline.LLAux

open DoubleMoralHazard.Baseline

noncomputable def tStep (P : Params) (wbar ju jo : ℝ) (st : ℝ × ℝ × ℝ) (e : ℝ × Bool) :
    ℝ × ℝ × ℝ :=
  let Wm := flow P wbar st.1 st.2.1 e.1
  let j := if e.2 then ju else jo
  (min (Wm + j) wbar, e.1, st.2.2 + max (Wm + j - wbar) 0)

lemma tenureState_eq_foldl (P : Params) (wbar ju jo w : ℝ) (h : PubHistory) :
    tenureState P wbar ju jo w h = h.foldl (tStep P wbar ju jo) (w, 0, 0) := rfl

lemma foldl_tStep_pay_mono (P : Params) (wbar ju jo : ℝ) (h : PubHistory) :
    ∀ st : ℝ × ℝ × ℝ, st.2.2 ≤ (h.foldl (tStep P wbar ju jo) st).2.2 := by
  induction h with
  | nil => intro st; simp
  | cons e h ih =>
    intro st
    simp only [List.foldl_cons]
    refine le_trans ?_ (ih _)
    simp only [tStep]
    linarith [le_max_right (flow P wbar st.1 st.2.1 e.1 + (if e.2 then ju else jo) - wbar) 0]

lemma tenureState_pay_nonneg (P : Params) (wbar ju jo w : ℝ) (h : PubHistory) :
    0 ≤ (tenureState P wbar ju jo w h).2.2 := by
  rw [tenureState_eq_foldl]
  exact foldl_tStep_pay_mono P wbar ju jo h (w, 0, 0)

lemma tenureState_append_pay (P : Params) (wbar ju jo w : ℝ) (h : PubHistory) (e : ℝ × Bool) :
    (tenureState P wbar ju jo w h).2.2 ≤ (tenureState P wbar ju jo w (h ++ [e])).2.2 := by
  rw [tenureState_eq_foldl, tenureState_eq_foldl, List.foldl_append]
  exact foldl_tStep_pay_mono P wbar ju jo [e] _

lemma tenureContract_pay_mono (P : Params) (wbar ju jo w : ℝ) (h : PubHistory) :
    Monotone ((tenureContract P wbar ju jo w).pay h) := by
  intro s t hst
  simp only [tenureContract]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact tenureState_pay_nonneg P wbar ju jo w h
  · linarith
  · exact le_rfl

end DoubleMoralHazard.Baseline.LLAux

open DoubleMoralHazard.Baseline DoubleMoralHazard.Baseline.LLAux in
theorem solution (P : Params) (wbar ju jo w : ℝ) :
    IsLimitedLiability (tenureContract P wbar ju jo w) := by
  refine ⟨tenureContract_pay_mono P wbar ju jo w, ?_, ?_⟩
  · intro t ht; simp [tenureContract, ht]
  · intro h e _
    refine le_trans ((tenureContract_pay_mono P wbar ju jo w h).leftLim_le le_rfl) ?_
    simp only [tenureContract]
    split_ifs with h1
    · exact le_rfl
    · exact tenureState_append_pay P wbar ju jo w h e
