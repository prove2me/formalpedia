-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.finiteMarkedPoissonRestrictionFromRectangleLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:27:13.426268+00:00
-- url     : https://prove2.me/submissions/3a92039f-3ce8-4e15-bc6d-c72c2de562eb

import Theorems.hex_69.hex_dc.Thm_Kyprianou_Ch06_Bridges_finiteMarkedEpochCountsFromMarginals
import Theorems.hex_64.hex_ff.Thm_Kyprianou_Ch06_Bridges_finiteMarkedPoissonRestriction
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false


/-- The extended-count finite-intensity rectangle laws and measurable count fibres alone suffice to recover the original Nat-valued Chapter 6 marked Poisson model on any finite-intensity measurable restriction. No separate simultaneous finiteness or natural-count measurability assumption is needed. -/
theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : Measure E)
    (Z : Ω → NNReal → Option E) (B : Set E)
    (hB : MeasurableSet B) (hBfin : n B < ⊤)
    (hMeas : ∀ t : NNReal, ∀ A : Set E, MeasurableSet A → n A < ⊤ →
      ∀ k : Nat, MeasurableSet {w | ({u : NNReal | 0 < u ∧ u ≤ t ∧
        ∃ e, Z w u = some e ∧ e ∈ A}).encard = (k : ENat)})
    (hRect : ∀ (k : Nat) (start stop : Fin k → NNReal)
      (A : Fin k → Set E) (counts : Fin k → Nat),
      (∀ i, start i ≤ stop i ∧ MeasurableSet (A i) ∧ n (A i) < ⊤) →
      (∀ i j : Fin k, i ≠ j → stop i ≤ start j ∨ stop j ≤ start i ∨
        Disjoint (A i) (A j)) →
      P {w | ∀ i : Fin k, ({u : NNReal | start i < u ∧ u ≤ stop i ∧
        ∃ e, Z w u = some e ∧ e ∈ A i}).encard = (counts i : ENat)} =
      ∏ i : Fin k, poissonMeasure ((stop i-start i)*(n (A i)).toNNReal) {counts i}) :
    Kyprianou.Ch06.IsMarkedPoissonPointProcess P (n.restrict B)
      (fun w t A => ({u : NNReal | 0 < u ∧ u ≤ t ∧
        ∃ e, Z w u = some e ∧ e ∈ A ∩ B}).ncard) := by
  have hAux (A : Set E) (hA : MeasurableSet A) (hf : n A < ⊤) :=
    Kyprianou.Ch06.Bridges.finiteMarkedEpochCountsFromMarginals P Z A (n A).toNNReal
      (fun t k => hMeas t A hA hf k) (by
        intro t k
        have h := hRect 1 (fun _ => 0) (fun _ => t) (fun _ => A) (fun _ => k)
          (fun _ => ⟨zero_le,hA,hf⟩)
          (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
        simpa using h)
  exact Kyprianou.Ch06.Bridges.finiteMarkedPoissonRestriction P n Z B hB hBfin
    (hAux B hB hBfin).1 (fun t A hA hf => (hAux A hA hf).2 t) hRect
