-- Prove2me | solution 1 for IntervalExplore.KT1.remark_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T05:51:29.305747+00:00
-- url     : https://prove2.me/submissions/bdc0bfdf-2332-41e8-803d-5cb7d54e1ec1

import Definitions.hex_3e.hex_4b.Def_IntervalExplore_KT1_Execution

set_option autoImplicit false

namespace IntervalExplore.KT1

namespace R1

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V] (W : World V) (H : SimpleGraph V)
  (hH : H ≤ W.graph) (T : ℕ)

theorem snap_eq (t : ℕ) (ht : t < T) :
    (extendWorld W H hH T).dynamic.snapshot t = W.dynamic.snapshot t := by
  show (if t < T then W.dynamic.snapshot t else W.dynamic.snapshot t ⊔ H) = _
  rw [if_pos ht]

theorem observe_eq (t : ℕ) (ht : t < T) (v : V) (inc : Option ℕ) :
    observe (extendWorld W H hH T) t v inc = observe W t v inc := by
  unfold observe
  rw [snap_eq W H hH T t ht]
  rfl

theorem step_eq (A : Alg) (t : ℕ) (ht : t < T) (s : RunState V) :
    step (extendWorld W H hH T) A t s = step W A t s := by
  unfold step
  simp only [observe_eq W H hH T t ht]
  split_ifs with h1
  · split
    · rfl
    · generalize hS : (extendWorld W H hH T).dynamic.snapshot t = S
      rw [snap_eq W H hH T t ht] at hS
      subst hS
      rfl
  · rfl

theorem state_eq (A : Alg) (t : ℕ) (ht : t ≤ T) :
    state (extendWorld W H hH T) A t = state W A t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show step _ A t (state _ A t) = step W A t (state W A t)
    rw [ih (by omega), step_eq W H hH T A t (by omega)]

theorem history_eq (A : Alg) (t : ℕ) (ht : t < T) :
    history (extendWorld W H hH T) A t = history W A t := by
  unfold history
  rw [state_eq W H hH T A t ht.le]
  dsimp only
  rw [observe_eq W H hH T t ht]

theorem decision_eq (A : Alg) (t : ℕ) (ht : t < T) :
    decision (extendWorld W H hH T) A t = decision W A t := by
  unfold decision
  rw [state_eq W H hH T A t ht.le, history_eq W H hH T A t ht]

end R1

open R1 in
theorem remark_1' {V : Type} [Fintype V] [DecidableEq V] (W : World V)
    (T : ℕ) (hT : IntervalConnected W.dynamic T) :
    ∃ H : SimpleGraph V, H.IsTree ∧ ∃ hH : H ≤ W.graph,
      (∀ t < T, H ≤ W.dynamic.snapshot t) ∧
      (∀ t, H ≤ (extendWorld W H hH T).dynamic.snapshot t) ∧
      IntervalConnected (extendWorld W H hH T).dynamic T ∧
      ∀ A : Alg,
        (∀ t < T, state W A t = state (extendWorld W H hH T) A t ∧
          history W A t = history (extendWorld W H hH T) A t ∧
          observe W t (state W A t).position (state W A t).incoming =
            observe (extendWorld W H hH T) t
              (state (extendWorld W H hH T) A t).position
              (state (extendWorld W H hH T) A t).incoming ∧
          decision W A t = decision (extendWorld W H hH T) A t) ∧
        (ExploresWithin (extendWorld W H hH T) A (T - 1) → ExploresWithin W A (T - 1)) := by
  obtain ⟨hT1, hwin⟩ := hT
  obtain ⟨H, hHle, hHt⟩ := (hwin 0).exists_isTree_le
  have hlow : ∀ t < T, H ≤ W.dynamic.snapshot t := by
    intro t ht
    refine hHle.trans ?_
    have := iInf_le (fun i : Fin T => W.dynamic.snapshot (0 + i.val)) ⟨t, ht⟩
    simpa using this
  have hHG : H ≤ W.graph := (hlow 0 (by omega)).trans (W.dynamic.subgraph 0)
  have hall : ∀ t, H ≤ (extendWorld W H hHG T).dynamic.snapshot t := by
    intro t
    show H ≤ (if t < T then W.dynamic.snapshot t else W.dynamic.snapshot t ⊔ H)
    split_ifs with ht
    · exact hlow t ht
    · exact le_sup_right
  refine ⟨H, hHt, hHG, hlow, hall, ⟨hT1, fun t => ?_⟩, fun A => ⟨fun t ht => ?_, ?_⟩⟩
  · exact hHt.connected.mono (le_iInf (fun i => hall _))
  · refine ⟨(state_eq W H hHG T A t ht.le).symm, (history_eq W H hHG T A t ht).symm, ?_,
      (decision_eq W H hHG T A t ht).symm⟩
    rw [state_eq W H hHG T A t ht.le, observe_eq W H hHG T t ht]
  · rintro ⟨t, htT, hterm, hvis⟩
    have ht : t < T := by omega
    refine ⟨t, htT, ?_, fun v => ?_⟩
    · unfold TerminatedAt at hterm ⊢
      rw [← decision_eq W H hHG T A t ht]; exact hterm
    · obtain ⟨s, hs, hsv⟩ := hvis v
      exact ⟨s, hs, by rw [← state_eq W H hHG T A s (by omega)]; exact hsv⟩

end IntervalExplore.KT1

open IntervalExplore.KT1 in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (W : World V)
    (T : ℕ) (hT : IntervalConnected W.dynamic T) :
    ∃ H : SimpleGraph V, H.IsTree ∧ ∃ hH : H ≤ W.graph,
      (∀ t < T, H ≤ W.dynamic.snapshot t) ∧
      (∀ t, H ≤ (extendWorld W H hH T).dynamic.snapshot t) ∧
      IntervalConnected (extendWorld W H hH T).dynamic T ∧
      ∀ A : Alg,
        (∀ t < T, state W A t = state (extendWorld W H hH T) A t ∧
          history W A t = history (extendWorld W H hH T) A t ∧
          observe W t (state W A t).position (state W A t).incoming =
            observe (extendWorld W H hH T) t
              (state (extendWorld W H hH T) A t).position
              (state (extendWorld W H hH T) A t).incoming ∧
          decision W A t = decision (extendWorld W H hH T) A t) ∧
        (ExploresWithin (extendWorld W H hH T) A (T - 1) → ExploresWithin W A (T - 1)) :=
  remark_1' W T hT

#print axioms solution
