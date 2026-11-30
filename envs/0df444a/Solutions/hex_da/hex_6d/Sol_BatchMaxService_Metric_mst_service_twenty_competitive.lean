-- Prove2me | solution 1 for BatchMaxService.Metric.mst_service_twenty_competitive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:12:56.90218+00:00
-- url     : https://prove2.me/submissions/af777a20-a7a5-4c6d-8b8b-da82534078db

import Theorems.hex_9f.hex_6a.Thm_BatchMaxService_Metric_approximate_tree_competitive
import Theorems.hex_aa.hex_63.Thm_BatchMaxService_Metric_primTree_approx
import Theorems.hex_06.hex_9a.Thm_BatchMaxService_Metric_primTree_work_le
import Theorems.hex_21.hex_38.Thm_BatchMaxService_Metric_phaseRun_trace
import Theorems.hex_88.hex_5c.Thm_BatchMaxService_Metric_oneBatchSchedule_feasible

open BatchMaxService.Metric

theorem solution :
    (∀ n (m : MetricSpace (Fin n)),
      letI : MetricSpace (Fin n) := m
      DeterministicOnline (algorithm4 (n := n))) ∧
    (∃ C d : ℕ, 0 < C ∧ ∀ n (m : MetricSpace (Fin n)) (I : RequestInput n),
      letI : MetricSpace (Fin n) := m
      (algorithm4 I).state.work ≤ C * (I.ids.card + 1)^d * (n + 1)^d) ∧
    (∀ n (m : MetricSpace (Fin n)) (I : RequestInput n),
      letI : MetricSpace (Fin n) := m
      let r := algorithm4 I
      r.finished = true ∧ r.undelivered = [] ∧ r.state.pending = ∅ ∧
      Feasible I r.state.log ∧ Feasible I (oneBatchSchedule I) ∧ OPT I < ⊤ ∧
      ENNReal.ofReal (cost I r.state.log) ≤ 20 * OPT I ∧
      (I.ids = ∅ → cost I r.state.log = 0 ∧ OPT I = 0)) := by
  obtain ⟨hA, hB⟩ := approximate_tree_competitive 2 (by norm_num)
  have hpoly : PolynomialTreeWork (fun n m => @primTree n m) := by
    refine ⟨100, 5, by norm_num, ?_⟩
    intro n m A _
    exact @primTree_work_le n m A
  have hapx : ∀ n (m : MetricSpace (Fin n)), TreeApproximation 2 (@primTree n m) :=
    fun n m => @primTree_approx n m
  refine ⟨?_, ?_, ?_⟩
  · intro n m
    exact (hA n m (@primTree n m) (hapx n m)).1
  · exact hB ⟨2, by norm_num⟩ (fun n m => @primTree n m) hapx hpoly
  · intro n m I
    letI : MetricSpace (Fin n) := m
    have hfe := oneBatchSchedule_feasible I
    obtain ⟨h1, h2, h3, h4, -⟩ := phaseRun_trace 2 (by norm_num) primTree (hapx n m) I
    obtain ⟨-, hR⟩ := hA n m primTree (hapx n m)
    obtain ⟨-, -, hratio⟩ := hR I
    have hOPTle : ∀ σ : Schedule n, Feasible I σ → OPT I ≤ ENNReal.ofReal (cost I σ) :=
      fun σ hσ => iInf_le (fun σ : {σ : Schedule n // Feasible I σ} =>
        ENNReal.ofReal (cost I σ.val)) ⟨σ, hσ⟩
    refine ⟨h1, h2, h3, h4, hfe, lt_of_le_of_lt (hOPTle _ hfe) ENNReal.ofReal_lt_top, ?_, ?_⟩
    · have : ENNReal.ofReal (4 * (2 * 2 + 1)) = 20 := by norm_num
      rw [this] at hratio
      exact hratio
    · intro hI
      have hlog : (algorithm4 I).state.log = [] := by
        have hs : arrivalStream I = [] := by
          unfold arrivalStream
          simp [hI]
        unfold algorithm4 phaseRun
        rw [hs, hI]
        simp [drive, installedDeadline, initialState]
      have hc : cost I (algorithm4 I).state.log = 0 := by
        rw [hlog]; simp [cost, movement, delay]
      refine ⟨hc, ?_⟩
      have hfe0 : Feasible I ([] : Schedule n) := by
        refine ⟨trivial, by simp, List.Pairwise.nil, by simp [hI]⟩
      apply le_antisymm _ (zero_le)
      have := hOPTle [] hfe0
      simpa [cost, movement, delay] using this
