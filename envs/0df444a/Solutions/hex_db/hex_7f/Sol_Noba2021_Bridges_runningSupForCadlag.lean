-- Prove2me | solution 1 for Noba2021.Bridges.runningSupForCadlag
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:56:43.078701+00:00
-- url     : https://prove2.me/submissions/7cff1b5b-751a-4b69-b377-f4d56e5434a3

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (hY : IsCadlag Y) (h₀ : Y 0 = 0) :
    let S := LevyExtrema.SBA.runSup Y
    Monotone S ∧ (∀ t, Y t ≤ S t ∧ 0 ≤ S t) ∧
      ∀ t, ContinuousWithinAt S (Ici t) t := by
  dsimp only
  let S := LevyExtrema.SBA.runSup Y
  have hb (t : ℝ≥0) : BddAbove (Y '' Icc 0 t) := by
    obtain ⟨B,hB,h⟩ := Noba2021.Bridges.cadlagCompactBound Y hY t
    exact ⟨B,fun _ ⟨u,hu,he⟩ => he ▸ (le_abs_self _).trans (h u hu.2)⟩
  have hM : Monotone S := by
    intro s t hst
    exact csSup_le_csSup (hb t) (⟨Y 0,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩)
      (image_mono (Icc_subset_Icc_right hst))
  have hdom (t : ℝ≥0) : Y t ≤ S t := le_csSup (hb t) ⟨t,⟨bot_le,le_rfl⟩,rfl⟩
  refine ⟨hM,fun t => ⟨hdom t, h₀ ▸ le_csSup (hb t) ⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩,?_⟩
  have hrepr (t : ℝ≥0) : S t = ⨆ u : Icc (0:ℝ≥0) t, Y u.1 := by
    change sSup (Y '' Icc 0 t) = sSup (range (fun u : Icc (0:ℝ≥0) t => Y u.1))
    congr 1
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
    · rintro ⟨u,rfl⟩
      exact ⟨u,u.2,rfl⟩
  exact AvramDividend.Classical.runningSup_right_continuous_of_right_continuous
    Y S hM hdom hrepr (fun t => (hY t).1.tendsto)
