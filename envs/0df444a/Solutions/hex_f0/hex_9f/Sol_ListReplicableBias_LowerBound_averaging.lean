-- Prove2me | solution 1 for ListReplicableBias.LowerBound.averaging
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:00:51.967693+00:00
-- url     : https://prove2.me/submissions/6bb8387e-b0a3-413f-b6ca-58276eedc1e0

import Mathlib
import Definitions.hex_a7.hex_69.Def_ListReplicableBias_LowerBound_ListReplicability
import Theorems.hex_ff.hex_63.Thm_ListReplicableBias_LowerBound_transcriptLaw_isProbabilityMeasure
import Theorems.hex_48.hex_b3.Thm_ListReplicableBias_LowerBound_measurableSet_outputEvent
import Theorems.hex_6b.hex_58.Thm_ListReplicableBias_LowerBound_measurableSet_some_image

noncomputable section

open MeasureTheory
open scoped ENNReal
open ListReplicableBias.LowerBound

namespace FIavg

theorem outputProb_finset_sum {d N : ℕ} (A : SamplingAlgorithm d N) (p : Fin d → ℝ)
    (hp : p ∈ cube d 0 1) (L : Finset (Fin d → ℝ)) :
    outputProb A p (some '' (L : Set (Fin d → ℝ))) = ∑ y ∈ L, outputProb A p {some y} := by
  haveI := transcriptLaw_isProbabilityMeasure A p hp
  unfold outputProb
  have hset : {z : A.Ω × (Fin N → Bool) | A.out z.1 z.2 ∈ some '' (L : Set (Fin d → ℝ))} =
      ⋃ y ∈ L, {z : A.Ω × (Fin N → Bool) | A.out z.1 z.2 ∈ ({some y} : Set _)} := by
    ext z; simp [eq_comm]
  rw [hset, measure_biUnion_finset, ENNReal.toReal_sum]
  · intro y _; exact measure_ne_top _ _
  · intro y _ y' _ hne
    refine Set.disjoint_left.2 fun z h1 h2 => hne ?_
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff] at h1 h2
    rw [h1] at h2; exact Option.some_injective _ h2
  · intro y _
    refine measurableSet_outputEvent A _ ?_
    have := measurableSet_some_image ({y} : Set (Fin d → ℝ)) (measurableSet_singleton y)
    simpa using this

end FIavg

theorem solution {d N : ℕ} (A : SamplingAlgorithm d N) (ε δ : ℝ)
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 8))
    (hA : IsListReplicable A (d + 1) ε δ)
    (p : Fin d → ℝ) (hp : p ∈ cube d 0 1) :
    ∃ L : Finset (Fin d → ℝ), L.Nonempty ∧ L.card ≤ d + 1 ∧
      (∀ y ∈ L, ‖y - p‖ ≤ ε) ∧
      1 - δ ≤ outputProb A p (some '' (L : Set (Fin d → ℝ))) ∧
      ∃ y ∈ L,
        (1 - δ) / (L.card : ℝ) ≤ outputProb A p {some y} ∧
        (7 : ℝ) / (8 * ((d : ℝ) + 1)) ≤ (1 - δ) / (L.card : ℝ) ∧
        (1 : ℝ) / (2 * ((d : ℝ) + 1)) ≤ (7 : ℝ) / (8 * ((d : ℝ) + 1)) := by
  obtain ⟨L, hcard, hacc, hprob⟩ := hA p hp
  have hsum := FIavg.outputProb_finset_sum A p hp L
  have hne : L.Nonempty := by
    rcases L.eq_empty_or_nonempty with h | h
    · exfalso; rw [hsum, h, Finset.sum_empty] at hprob; linarith [hδ.2]
    · exact h
  have hcpos : (0 : ℝ) < L.card := by exact_mod_cast hne.card_pos
  refine ⟨L, hne, hcard, hacc, hprob, ?_⟩
  obtain ⟨y, hy, hle⟩ : ∃ y ∈ L, (1 - δ) / (L.card : ℝ) ≤ outputProb A p {some y} := by
    refine Finset.exists_le_of_sum_le hne ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcpos.ne', ← hsum]
    exact hprob
  refine ⟨y, hy, hle, ?_, ?_⟩
  · have hc : (L.card : ℝ) ≤ d + 1 := by exact_mod_cast hcard
    rw [div_le_div_iff₀ (by positivity) hcpos]
    nlinarith [hδ.2]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
