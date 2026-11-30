-- Prove2me | solution 1 for SortingCounterexamples.Optimal.LB.queries_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:46:09.479168+00:00
-- url     : https://prove2.me/submissions/74731031-5fdb-46df-9e74-58cc9661fd8a

import Mathlib
import Definitions.hex_96.hex_6b.Def_SortingCounterexamples_Optimal_Protocol

open MeasureTheory
open scoped ENNReal

open SortingCounterexamples.Optimal

namespace F6Meas

theorem le_queries_iff {n : ℕ} (L : DetLearner n) (O : Oracle n) (m : ℕ) :
    (m : ℕ∞) ≤ queries L O ↔ ∀ t < m, run L O t ≠ none := by
  unfold queries
  simp only [le_iInf_iff]
  constructor
  · intro h t ht hrun
    have := h t hrun
    have : m ≤ t := by exact_mod_cast this
    omega
  · intro h t hrun
    by_contra hc
    have hc' : t < m := by
      have : (t : ℕ∞) < m := lt_of_not_ge hc
      exact_mod_cast this
    exact h t hc' hrun

instance {n : ℕ} : Countable (Transcript n) := inferInstance

theorem run_meas {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (L : Ω → DetLearner n)
    (hL : IsRandomizedLearner L) (O : Oracle n) (t : ℕ) (v : Option (Transcript n)) :
    MeasurableSet {ω | run (L ω) O t = v} := by
  induction t generalizing v with
  | zero =>
    show MeasurableSet {_ω | (some [] : Option (Transcript n)) = v}
    exact MeasurableSet.const _
  | succ t ih =>
    have : {ω | run (L ω) O (t+1) = v} = (({ω | run (L ω) O t = none} ∩
        {_ω | (none : Option (Transcript n)) = v}) ∪
        ⋃ (h : Transcript n), ⋃ (π : Ranking n), ({ω | run (L ω) O t = some h} ∩ {ω | L ω h = π} ∩
          {_ω | ((O h π).map fun s => h ++ [(π, s)]) = v})) := by
      ext ω
      simp only [run, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion]
      cases hr : run (L ω) O t with
      | none => simp
      | some h =>
        simp only [Option.bind_some, reduceCtorEq, false_and, false_or, Option.some.injEq]
        constructor
        · intro hv; exact ⟨h, L ω h, ⟨⟨rfl, rfl⟩, hv⟩⟩
        · rintro ⟨h', π, ⟨⟨rfl, rfl⟩, hv⟩⟩; exact hv
    rw [this]
    exact ((ih none).inter (MeasurableSet.const _)).union
      (MeasurableSet.iUnion fun h => MeasurableSet.iUnion fun π =>
        ((ih _).inter (hL h π)).inter (MeasurableSet.const _))

end F6Meas

open F6Meas in
theorem solution {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (L : Ω → DetLearner n)
    (hL : IsRandomizedLearner L) (O : Oracle n) :
    Measurable (fun ω => ((queries (L ω) O : ℕ∞) : ℝ≥0∞)) := by
  have hle : ∀ m : ℕ, MeasurableSet {ω | (m : ℕ∞) ≤ queries (L ω) O} := by
    intro m
    have : {ω | (m : ℕ∞) ≤ queries (L ω) O} = ⋂ t ∈ Finset.range m, {ω | run (L ω) O t = none}ᶜ := by
      ext ω; simp [le_queries_iff]
    rw [this]
    exact Finset.measurableSet_biInter _ fun t _ => (run_meas L hL O t none).compl
  have hQ : Measurable (fun ω => queries (L ω) O) := by
    apply measurable_to_countable'
    intro x
    induction x using ENat.recTopCoe with
    | top =>
      have : (fun ω => queries (L ω) O) ⁻¹' {⊤} = ⋂ m : ℕ, {ω | (m : ℕ∞) ≤ queries (L ω) O} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq]
        constructor
        · intro h m; rw [h]; exact le_top
        · intro h; exact top_le_iff.1 ((ENat.forall_natCast_le_iff_le).1 (fun a _ => h a))  
      rw [this]; exact MeasurableSet.iInter hle
    | coe m =>
      have : (fun ω => queries (L ω) O) ⁻¹' {(m : ℕ∞)} =
          {ω | (m : ℕ∞) ≤ queries (L ω) O} \ {ω | ((m + 1 : ℕ) : ℕ∞) ≤ queries (L ω) O} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_diff, Set.mem_setOf_eq]
        constructor
        · intro h; rw [h]; refine ⟨le_rfl, ?_⟩; push_cast; exact not_le.2 (ENat.lt_add_one_iff (by simp) |>.2 le_rfl)
        · rintro ⟨h1, h2⟩
          push Not at h2
          have : queries (L ω) O ≤ m := by
            rw [Nat.cast_add, Nat.cast_one] at h2
            exact Order.le_of_lt_add_one h2
          exact le_antisymm this h1
      rw [this]; exact (hle m).diff (hle (m + 1))
  exact (measurable_of_countable _ |>.comp hQ)
