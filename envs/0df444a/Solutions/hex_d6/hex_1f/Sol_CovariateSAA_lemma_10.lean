-- Prove2me | solution 1 for CovariateSAA.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T22:23:30.091041+00:00
-- url     : https://prove2.me/submissions/13a7e611-9827-4c59-80dd-2f58a1b949ab

import Mathlib
import Definitions.hex_d2.hex_ec.Def_CovariateSAA_Optim

open CovariateSAA

theorem solution {dw : ℕ} (W : Set (EuclideanSpace ℝ (Fin dw))) (hWc : IsCompact W)
    (hWne : W.Nonempty) (h : EuclideanSpace ℝ (Fin dw) → ℝ) (hh : LowerSemicontinuousOn h W) :
    ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∀ w ∈ W,
      δ ≤ Metric.infDist w (argminSet h W) → minVal h W + κ ≤ h w := by
  intro δ hδ
  obtain ⟨m, hmW, hm⟩ := hh.exists_isMinOn hWne hWc
  have hmin : minVal h W = h m := by
    unfold minVal
    apply IsLeast.csInf_eq
    exact ⟨⟨m, hmW, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hm hw⟩
  set K := W ∩ {w | δ ≤ Metric.infDist w (argminSet h W)} with hK
  have hKc : IsCompact K :=
    hWc.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
  by_cases hKe : K.Nonempty
  · obtain ⟨w', hw'K, hw'⟩ := (hh.mono Set.inter_subset_left).exists_isMinOn hKe hKc
    refine ⟨h w' - h m, ?_, ?_⟩
    · have hge : h m ≤ h w' := hm hw'K.1
      rcases hge.lt_or_eq with hlt | heq
      · linarith
      · exfalso
        have hmem : w' ∈ argminSet h W := ⟨hw'K.1, fun z hz => by rw [← heq]; exact hm hz⟩
        have h2 := hw'K.2
        simp only [Set.mem_setOf_eq] at h2
        rw [Metric.infDist_zero_of_mem hmem] at h2
        linarith
    · intro w hw hd
      have hwK : w ∈ K := ⟨hw, hd⟩
      rw [hmin]
      have : h w' ≤ h w := hw' hwK
      linarith
  · refine ⟨1, one_pos, ?_⟩
    intro w hw hd
    exact absurd ⟨w, hw, hd⟩ hKe
