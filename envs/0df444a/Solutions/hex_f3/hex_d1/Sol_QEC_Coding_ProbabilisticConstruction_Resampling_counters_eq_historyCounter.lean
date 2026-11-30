-- Prove2me | solution 1 for QEC.Coding.ProbabilisticConstruction.Resampling.counters_eq_historyCounter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-09T19:25:41.34195+00:00
-- url     : https://prove2.me/submissions/b5b7ee3c-99dc-4e0a-86e2-0d3d2453d9bd

import Definitions.hex_91.hex_c3.Def_QEC_Coding_ProbabilisticConstruction_Resampling_HistoryCounters
import Mathlib.Data.List.OfFn
import Definitions.hex_6d.hex_38.Def_QEC_Coding_ProbabilisticConstruction_Resampling_ExecutionWitness
import Theorems.hex_7b.hex_a3.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_occurrenceHistory_length
import Theorems.hex_97.hex_e3.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_historyCounter_succ
import Theorems.hex_e2.hex_83.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_advance_of_mem
import Theorems.hex_5f.hex_c1.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_advance_of_notMem
import Theorems.hex_ad.hex_e8.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_counters_succ_of_some
import Theorems.hex_04.hex_a1.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_mem_closedNeighbors
import Theorems.hex_16.hex_a4.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_nil_mem_witnessPaths
import Theorems.hex_5c.hex_48.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_witnessPartition_zero
import Theorems.hex_84.hex_f6.Thm_QEC_Coding_ProbabilisticConstruction_avoid_empty
import Theorems.hex_9b.hex_17.Thm_QEC_Coding_ProbabilisticConstruction_avoid_insert
attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.advance_of_mem
attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.advance_of_notMem
attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.mem_closedNeighbors
attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.nil_mem_witnessPaths
attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.witnessPartition_zero
attribute [local simp] QEC.Coding.ProbabilisticConstruction.avoid_empty
attribute [local simp] QEC.Coding.ProbabilisticConstruction.avoid_insert


attribute [local simp] QEC.Coding.ProbabilisticConstruction.Resampling.occurrenceHistory_length

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ProbabilisticConstruction QEC.Coding.ProbabilisticConstruction.Resampling
variable {I V : Type*} [Fintype I] [LinearOrder I] [Fintype V] [DecidableEq V]
variable {X : V → Type*} [∀ v, MeasurableSpace (X v)]
variable (vars : I → Finset V) (bad : ∀ i, Set (∀ v : vars i, X v))
variable [∀ i, DecidablePred (· ∈ bad i)]
namespace QEC.Coding.ProbabilisticConstruction.Resampling
theorem _root_.solution (R : Table (X := X)) (root : I) (L : List I)
    (hlog : ∀ k ≤ L.length, selected vars bad R k = some (historyLabel root L k))
    (n : ℕ) (hn : n ≤ L.length) (v : V) :
    counters vars bad R n v = historyCounter vars root L n v := by
  induction n with
  | zero => simp [counters, historyCounter]
  | succ n ih =>
    have hnl : n ≤ L.length := by omega
    rw [counters_succ_of_some vars bad R n _ (hlog n hnl), advance,
      historyCounter_succ, ih hnl]
end QEC.Coding.ProbabilisticConstruction.Resampling
