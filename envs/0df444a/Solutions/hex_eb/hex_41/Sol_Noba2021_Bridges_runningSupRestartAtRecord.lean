-- Prove2me | solution 1 for Noba2021.Bridges.runningSupRestartAtRecord
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:31:38.397654+00:00
-- url     : https://prove2.me/submissions/f62cf416-872d-4276-8bc5-e931b8a32486

import Definitions.hex_80.hex_e4.Def_LevyExtrema_SBA_runSup
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (X : ℝ≥0 → ℝ) (s u : ℝ≥0)
    (hRecord : ∀ t < s, X t ≤ X s)
    (hB : BddAbove (X '' Icc 0 (s+u))) :
    LevyExtrema.SBA.runSup X (s+u) = X s +
      LevyExtrema.SBA.runSup (fun t => X (s+t)-X s) u := by
  let Y (t : ℝ≥0) := X (s+t)-X s
  change sSup (X '' Icc 0 (s+u)) = X s + sSup (Y '' Icc 0 u)
  have hY : BddAbove (Y '' Icc 0 u) := by
    obtain ⟨B,hB⟩ := hB
    refine ⟨B-X s,?_⟩
    rintro z ⟨t,ht,rfl⟩
    apply sub_le_sub_right
    exact hB ⟨s+t,⟨bot_le,add_le_add le_rfl ht.2⟩,rfl⟩
  have hY₀ : 0 ≤ sSup (Y '' Icc 0 u) := by
    have hh := le_csSup hY (show Y 0 ∈ Y '' Icc 0 u from ⟨0,⟨bot_le,bot_le⟩,rfl⟩)
    simpa only [Y,add_zero,sub_self] using hh
  have hX0 : (X '' Icc 0 (s+u)).Nonempty := ⟨X 0,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩
  have hY0 : (Y '' Icc 0 u).Nonempty := ⟨Y 0,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩
  apply le_antisymm
  · apply csSup_le hX0
    rintro _ ⟨t,ht,rfl⟩
    rcases lt_or_ge t s with hlt | hge
    · linarith [hRecord t hlt]
    · have hrt : s+(t-s) = t := add_tsub_cancel_of_le hge
      have htu : t-s ≤ u := (tsub_le_iff_right).mpr (by simpa only [add_comm] using ht.2)
      have hh := le_csSup hY (show Y (t-s) ∈ Y '' Icc 0 u from ⟨t-s,⟨bot_le,htu⟩,rfl⟩)
      change X (s+(t-s))-X s ≤ _ at hh
      rw [hrt] at hh
      linarith
  · have hh : sSup (Y '' Icc 0 u) ≤ sSup (X '' Icc 0 (s+u))-X s := by
      apply csSup_le hY0
      rintro _ ⟨t,ht,rfl⟩
      change X (s+t)-X s ≤ _
      exact sub_le_sub_right (le_csSup hB ⟨s+t,⟨bot_le,add_le_add le_rfl ht.2⟩,rfl⟩) _
    linarith
