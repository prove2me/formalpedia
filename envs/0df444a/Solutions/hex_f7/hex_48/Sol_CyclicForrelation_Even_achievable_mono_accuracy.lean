-- Prove2me | solution 1 for CyclicForrelation.Even.achievable_mono_accuracy
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-11-27T17:01:38.33732+00:00
-- url     : https://prove2.me/submissions/99c1ae0c-3b86-4f06-b147-7e5669dd7f38

import Definitions.hex_78.hex_d0.Def_CyclicForrelation_Even_complexity

open CyclicForrelation.Even MeasureTheory

theorem solution (n k : ℕ) (ε ε' : ℝ) (hεε' : ε ≤ ε') (p : ℝ) (q : ℕ)
    (h : Achievable n k ε p q) : Achievable n k ε' p q := by
  obtain ⟨A, hc, he⟩ := h
  letI : MeasurableSpace A.Seed := A.seedMeasurable
  refine ⟨A, hc, ?_⟩
  intro f
  refine ⟨?_, ?_⟩
  · -- Split the success event according to the (countably many) possible answer lists.
    have hset : {s | |runAlgorithm A f s - traceTarget n k f| ≤ ε'} =
        ⋃ l : List Bool, ({s | (A.queries s).map f = l} ∩
          {s | |A.output s l - traceTarget n k f| ≤ ε'}) := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hs
        exact ⟨_, rfl, hs⟩
      · rintro ⟨l, hl, hs⟩
        subst hl
        exact hs
    rw [hset]
    refine MeasurableSet.iUnion (fun l => MeasurableSet.inter ?_ ?_)
    · -- The query list is measurable into the discrete σ-algebra.
      exact A.queries_measurable
        (show MeasurableSet[⊤] {L : List (Fin k × Cube n) | L.map f = l} from
          MeasurableSpace.measurableSet_top)
    · -- For a fixed answer list the postprocessor is measurable in the seed.
      have hf : Measurable (fun s => |A.output s l - traceTarget n k f|) :=
        continuous_abs.measurable.comp ((A.output_measurable l).sub_const _)
      exact measurableSet_le hf measurable_const
  · -- The ε-success event is contained in the ε'-success event.
    refine (he f).2.trans (measure_mono ?_)
    intro s hs
    exact le_trans hs hεε'
