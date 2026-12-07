-- Prove2me | solution 1 for MTSActionPredictions.SyncRestart.eq_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:45:59.897756+00:00
-- url     : https://prove2.me/submissions/026d83b6-8060-4265-a89b-f495f91e1405

import Definitions.hex_2b.hex_41.Def_MTSActionPredictions_SyncRestart_Algorithm

open scoped ENNReal BigOperators
open MeasureTheory

namespace MTSActionPredictions.SyncRestart

noncomputable def trajPre {M : Type*} [MetricSpace M]
    (q : List (Task M)) (O : ℕ → M) (n : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, (edist (O i) (O (i + 1)) + (q.getD i (fun _ => 0)) (O (i + 1)))

noncomputable def syncPre {M : Type*} [MetricSpace M]
    (H s : ℕ) (P O : ℕ → M) (n : ℕ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, if (i + 1) % H = s then edist (P (i + 1)) (O (i + 1)) else 0

theorem run_invariant {Ω M : Type*} [MetricSpace M]
    (A : Rule Ω M) (tape : ℕ → Ω) (H s : ℕ)
    (x : M) (q : List (Task M)) (P O : ℕ → M) (hO : O 0 = x) (n : ℕ) :
    (run A tape x q P H s n).costSync + edist (run A tape x q P H s n).post (O n) ≤
      (run A tape x q P H s n).costAlg + trajPre q O n + 2 * syncPre H s P O n := by
  induction n with
  | zero => simp [run, trajPre, syncPre, hO]
  | succ n ih =>
    set st := run A tape x q P H s n with hst
    set c := q.getD n (fun _ => 0)
    set a := A (tape st.seedIndex) st.anchor (st.history ++ [c])
    have htri : edist a (O (n + 1)) ≤
        edist st.post a + edist st.post (O n) + edist (O n) (O (n + 1)) := by
      calc edist a (O (n + 1)) ≤ edist a (O n) + edist (O n) (O (n + 1)) := edist_triangle _ _ _
        _ ≤ (edist a st.post + edist st.post (O n)) + edist (O n) (O (n + 1)) := by
          gcongr; exact edist_triangle _ _ _
        _ = _ := by rw [edist_comm a st.post]
    have hT : trajPre q O (n + 1) = trajPre q O n + (edist (O n) (O (n + 1)) + c (O (n + 1))) := by
      simp [trajPre, Finset.sum_range_succ, c]
    have hS : syncPre H s P O (n + 1) = syncPre H s P O n +
        (if (n + 1) % H = s then edist (P (n + 1)) (O (n + 1)) else 0) := by
      simp [syncPre, Finset.sum_range_succ]
    rw [hT, hS]
    by_cases hs : (n + 1) % H = s
    · have hrun : run A tape x q P H s (n + 1) =
          ⟨P (n + 1), [], n + 1, a, P (n + 1), st.costAlg + edist st.post a + c a,
            st.costSync + edist a (P (n + 1))⟩ := by
        simp only [run, hs, if_true]; rfl
      rw [hrun, if_pos hs]
      dsimp only
      have h2 : edist a (P (n + 1)) ≤ edist a (O (n + 1)) + edist (P (n + 1)) (O (n + 1)) := by
        calc edist a (P (n + 1)) ≤ edist a (O (n + 1)) + edist (O (n + 1)) (P (n + 1)) :=
              edist_triangle _ _ _
          _ = _ := by rw [edist_comm (O (n + 1))]
      calc st.costSync + edist a (P (n + 1)) + edist (P (n + 1)) (O (n + 1))
          ≤ st.costSync + (edist st.post a + edist st.post (O n) + edist (O n) (O (n + 1)) +
              edist (P (n + 1)) (O (n + 1))) + edist (P (n + 1)) (O (n + 1)) := by
            gcongr; exact h2.trans (by gcongr)
        _ = (st.costSync + edist st.post (O n)) + edist st.post a + edist (O n) (O (n + 1)) +
              2 * edist (P (n + 1)) (O (n + 1)) := by rw [two_mul]; ring
        _ ≤ (st.costAlg + trajPre q O n + 2 * syncPre H s P O n) + edist st.post a +
              edist (O n) (O (n + 1)) + 2 * edist (P (n + 1)) (O (n + 1)) := by gcongr
        _ ≤ st.costAlg + edist st.post a + c a +
              (trajPre q O n + (edist (O n) (O (n + 1)) + c (O (n + 1)))) +
              2 * (syncPre H s P O n + edist (P (n + 1)) (O (n + 1))) := by
            rw [mul_add]
            calc _ = st.costAlg + edist st.post a + 0 +
                  (trajPre q O n + (edist (O n) (O (n + 1)) + 0)) +
                  (2 * syncPre H s P O n + 2 * edist (P (n + 1)) (O (n + 1))) := by ring
              _ ≤ _ := by gcongr <;> exact zero_le
    · have hrun : run A tape x q P H s (n + 1) =
          ⟨st.anchor, st.history ++ [c], st.seedIndex, a, a, st.costAlg + edist st.post a + c a,
            st.costSync⟩ := by
        simp only [run, hs, if_false]; rfl
      rw [hrun, if_neg hs]
      dsimp only
      calc st.costSync + edist a (O (n + 1))
          ≤ st.costSync + (edist st.post a + edist st.post (O n) + edist (O n) (O (n + 1))) := by
            gcongr
        _ = (st.costSync + edist st.post (O n)) + edist st.post a + edist (O n) (O (n + 1)) := by
            ring
        _ ≤ (st.costAlg + trajPre q O n + 2 * syncPre H s P O n) + edist st.post a +
              edist (O n) (O (n + 1)) := by gcongr
        _ ≤ st.costAlg + edist st.post a + c a +
              (trajPre q O n + (edist (O n) (O (n + 1)) + c (O (n + 1)))) +
              2 * (syncPre H s P O n + 0) := by
            calc _ = st.costAlg + edist st.post a + 0 +
                  (trajPre q O n + (edist (O n) (O (n + 1)) + 0)) +
                  2 * (syncPre H s P O n + 0) := by ring
              _ ≤ _ := by gcongr <;> exact zero_le

theorem trajPre_length {M : Type*} [MetricSpace M] (q : List (Task M)) (O : ℕ → M) :
    trajPre q O q.length = trajectoryCost q O := by
  unfold trajPre trajectoryCost
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [List.getD_eq_getElem _ _ i.isLt]
  rfl

theorem syncPre_eq {M : Type*} [MetricSpace M] (T H s : ℕ) (P O : ℕ → M) :
    syncPre H s P O T = syncError T H s P O := by
  unfold syncPre syncError
  rw [← Fin.sum_univ_eq_sum_range]

end MTSActionPredictions.SyncRestart

open MTSActionPredictions.SyncRestart in
theorem solution {Ω M : Type*} [MetricSpace M]
    (A : Rule Ω M) (tape : ℕ → Ω) (H : ℕ) (hH : 1 ≤ H)
    (x : M) (q : List (MTSActionPredictions.SyncRestart.Task M)) (P O : ℕ → M)
    (hP : P 0 = x) (hO : O 0 = x) (s : Fin H) :
    (run A tape x q P H s.val q.length).costSync ≤
      (run A tape x q P H s.val q.length).costAlg + trajectoryCost q O +
        2 * syncError q.length H s.val P O := by
  have h := run_invariant A tape H s.val x q P O hO q.length
  rw [trajPre_length, syncPre_eq] at h
  exact le_trans le_self_add h
