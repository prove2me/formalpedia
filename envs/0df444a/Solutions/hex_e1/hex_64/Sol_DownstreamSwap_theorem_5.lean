-- Prove2me | solution 1 for DownstreamSwap.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:14:46.309676+00:00
-- url     : https://prove2.me/submissions/eef7722d-64d2-4409-9395-9b7834dd8b84

import Theorems.hex_2a.hex_f3.Thm_DownstreamSwap_partition_bias_forecaster
import Theorems.hex_8d.hex_d9.Thm_DownstreamSwap_lemma_1
open DownstreamSwap
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (k : ℕ) [NeZero k] (T : ℕ), 1 ≤ T →
      ∀ C : Set (Fin d → ℝ), C.Nonempty → Convex ℝ C → IsCompact C → C ⊆ cube d →
      ∃ F : Strategy d, IsStrategyIn C F ∧ ∀ A : Strategy d, IsStrategyIn C A →
        ∀ L : ℝ, 0 ≤ L → IsLipBound C L →
          law F A T {π | ¬ ((∀ t, (π t).1 ∈ C ∧ (π t).2 ∈ C) ∧
              mdsr C k π ≤ c * d * L * Real.sqrt (k * T * Real.log T))} ≤
            ENNReal.ofReal (1 / (T : ℝ) ^ (2 * d)) := by
  classical
  obtain ⟨b, hb, h⟩ := partition_bias_forecaster
  refine ⟨2*b, by positivity, ?_⟩
  intro d hd k hk T hT C hC hc hcompact hcub
  obtain ⟨P, hP, F, hF, htail⟩ := h d hd k T hT C hC hc hcompact hcub
  refine ⟨F, hF, ?_⟩
  intro A hA L hL hlip
  refine le_trans (MeasureTheory.measure_mono ?_) (htail A hA)
  intro π hbad hgood
  have hp := hgood.1
  have hπ (t) := And.intro (hP (hp t).1) (hp t).2
  apply hbad
  refine ⟨hπ, ?_⟩
  haveI : Nonempty {u : Fin k → (Fin d → ℝ) → ℝ // IsUtility C u} :=
    ⟨⟨fun _ _ => 0, fun _ => ⟨by intro x hx y hy θ hθ hθ'; simp, by simp⟩⟩⟩
  apply ciSup_le
  intro u
  let ρ (z : P) := br u.val (z : Fin d → ℝ)
  have hρ : ρ ∈ realizablePartitions C P k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.val, u.property, fun _ => rfl⟩
  have hbias : totalBias π ρ = ∑ a, bias π (brRegion C u.val a) := by
    unfold totalBias
    apply Finset.sum_congr rfl
    intro a _
    unfold bias
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    simp [brRegion, (hπ t).1, (hp t).1, ρ]
  have ht := hgood.2 ρ hρ
  rw [hbias] at ht
  calc
    _ ≤ _ := lemma_1 C hc hcompact u.val u.property L
      (fun a => hlip _ (u.property a).1 (u.property a).2) π hπ
    _ ≤ 2 * L * (b * d * Real.sqrt (k * T * Real.log T)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by ring
