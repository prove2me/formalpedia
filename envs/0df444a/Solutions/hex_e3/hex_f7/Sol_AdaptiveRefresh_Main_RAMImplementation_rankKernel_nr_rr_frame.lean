-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.rankKernel_nr_rr_frame
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:23:18.893361+00:00
-- url     : https://prove2.me/submissions/e842d628-1321-4a11-bbb6-e99d64ca9d42

import Definitions.hex_d4.hex_1c.Def_AdaptiveRefresh_Main_RAMInitRefreshCode

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private def rankInstrPreserves (i : ArithmeticInstruction) : Bool :=
  match i with
  | .natConst d _ | .natAdd d _ _ | .natSub d _ _ | .natLoad d _ =>
      decide (61 ≤ d ∧ d < 67)
  | .natStore .. | .realStore .. => false
  | .realConst d _ | .realAdd d _ _ | .realSub d _ _ | .realMul d _ _ | .realDiv d _ _ | .realLoad d _ =>
      decide (d = 61 ∨ d = 62)
  | .natBranch .. | .realBranch .. | .jump .. | .halt => true

private theorem rankKernel_preserves_check :
    ∀ i ∈ rankKernel, rankInstrPreserves i = true := by
  intro i hi
  simp only [rankKernel, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem _root_.solution (k : ℕ) (s : ArithmeticState) :
    (∀ r, r < 61 ∨ 67 ≤ r → ((arithmeticStep rankKernel)^[k] s).nr r = s.nr r) ∧
    (∀ r, r ≠ 61 → r ≠ 62 → ((arithmeticStep rankKernel)^[k] s).rr r = s.rr r) ∧
    ((arithmeticStep rankKernel)^[k] s).nm = s.nm ∧
    ((arithmeticStep rankKernel)^[k] s).rm = s.rm := by
  induction k generalizing s with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  | succ k ih =>
    have hstep :
        (∀ r, r < 61 ∨ 67 ≤ r → (arithmeticStep rankKernel s).nr r = s.nr r) ∧
        (∀ r, r ≠ 61 → r ≠ 62 → (arithmeticStep rankKernel s).rr r = s.rr r) ∧
        (arithmeticStep rankKernel s).nm = s.nm ∧
        (arithmeticStep rankKernel s).rm = s.rm := by
      cases hh : s.halted with
      | true => simp [arithmeticStep, hh]
      | false =>
        cases hget : rankKernel[s.pc]? with
        | none => simp [arithmeticStep, hh, hget]
        | some ins =>
          have hchk := rankKernel_preserves_check ins (List.mem_of_getElem? hget)
          cases ins <;> simp [rankInstrPreserves] at hchk <;> simp [arithmeticStep, hh, hget]
          all_goals (try split)
          all_goals first
            | exact fun r hr => Function.update_of_ne (by omega) _ _
            | exact fun r h1 h2 => Function.update_of_ne (by omega) _ _
            | exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
    obtain ⟨hnr, hrr, hnm, hrm⟩ := ih (arithmeticStep rankKernel s)
    simp only [Function.iterate_succ_apply]
    exact ⟨fun r hr => (hnr r hr).trans (hstep.1 r hr),
      fun r h1 h2 => (hrr r h1 h2).trans (hstep.2.1 r h1 h2),
      hnm.trans hstep.2.2.1,
      hrm.trans hstep.2.2.2⟩

end AdaptiveRefresh.Main.RAMImplementation


