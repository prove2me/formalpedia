-- Prove2me | solution 1 for Mata2024.Bridges.exitOccupationCongrOnNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:40:46.257291+00:00
-- url     : https://prove2.me/submissions/5cfe7e59-c803-4ac6-8d48-e7fc6515d5e2

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (q b x : ℝ) (hx : 0≤x)
    (f g : ℝ→ℝ) (h : EqOn f g (Ici 0)) :
    exitOccupation M q b x f = exitOccupation M q b x g := by
  unfold exitOccupation occupation
  simp only
  congr 1
  funext ω
  apply integral_congr_ae
  have h0 : ∀ᵐ t : ℝ ∂(volume.restrict (Ici (0:ℝ))), t ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Ici]
    have : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
      have := (Set.countable_singleton (0:ℝ)).ae_notMem (volume : Measure ℝ)
      filter_upwards [this] with t ht using by simpa using ht
    filter_upwards [this] with t ht _ using ht
  have h1 : ∀ᵐ t : ℝ ∂(volume.restrict (Ici (0:ℝ))), t ∈ Ici (0:ℝ) := ae_restrict_mem measurableSet_Ici
  filter_upwards [h0, h1] with t ht0 ht1
  have htpos : 0 < t := lt_of_le_of_ne ht1 (Ne.symm ht0)
  by_cases hc : ((t.toNNReal : ℝ≥0) : WithTop ℝ≥0) <
      min (firstAbove (fun t ω => x + M.X t ω) b ω) (firstBelow (fun t ω => x + M.X t ω) 0 ω)
  · rw [if_pos hc, if_pos hc]
    have hnn : 0 ≤ x + M.X t.toNNReal ω := by
      by_contra hneg
      push_neg at hneg
      have hs : 0 < t.toNNReal := Real.toNNReal_pos.mpr htpos
      have : firstBelow (fun t ω => x + M.X t ω) 0 ω ≤ ((t.toNNReal : ℝ≥0) : WithTop ℝ≥0) :=
        sInf_le ⟨t.toNNReal, hs, hneg, rfl⟩
      exact absurd (lt_of_lt_of_le hc (min_le_right _ _)) (not_lt.mpr this)
    rw [h hnn]
  · rw [if_neg hc, if_neg hc]
