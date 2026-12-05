-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.infimumReflectionRestartAtCurrentHeightV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:11:05.894684+00:00
-- url     : https://prove2.me/submissions/650bb469-6dff-492d-a436-7386a9dddd88

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem solution (f : ℝ≥0 → ℝ) (x : ℝ) (r t : ℝ≥0)
    (hB : ∀ u : ℝ≥0, BddBelow {y : ℝ | ∃ s : ℝ≥0, s ≤ u ∧ y = f s}) :
    reflectAtInf (fun s (_ : Unit) => f s) x (r+t) () =
      reflectAtInf (fun s (_ : Unit) => f (r+s) - f r)
        (reflectAtInf (fun s (_ : Unit) => f s) x r ()) t () := by
  let S : Set ℝ := {y | ∃ s : ℝ≥0, s ≤ r+t ∧ y = f s}
  let M : Set ℝ := {y | ∃ s : ℝ≥0, s ≤ r ∧ y = f s}
  let T : Set ℝ := {y | ∃ s : ℝ≥0, s ≤ t ∧ y = f (r+s) - f r}
  have hSB : BddBelow S := hB _
  have hMB : BddBelow M := hB _
  have hST (s : ℝ≥0) (hs : s ≤ t) : f (r+s) ∈ S :=
    ⟨r+s, add_le_add le_rfl hs, rfl⟩
  have hSM : M ⊆ S := by
    rintro z ⟨s, hs, rfl⟩
    exact ⟨s, hs.trans (le_add_of_nonneg_right (zero_le : 0 ≤ t)), rfl⟩
  have hMr : f r ∈ M := ⟨r, le_rfl, rfl⟩
  have hrS := hSM hMr
  have h0T : (0 : ℝ) ∈ T := ⟨0, zero_le, by simp⟩
  have hTB : BddBelow T := by
    obtain ⟨b, hb⟩ := hSB
    refine ⟨b - f r, ?_⟩
    rintro z ⟨s, hs, rfl⟩
    exact sub_le_sub_right (hb (hST s hs)) _
  have hInf : sInf S = min (sInf M) (f r + sInf T) := by
    apply le_antisymm
    · apply le_min
      · apply le_csInf ⟨f r, hMr⟩
        exact fun z hz => csInf_le hSB (hSM hz)
      · have hAux : sInf S - f r ≤ sInf T := by
          apply le_csInf ⟨0, h0T⟩
          rintro z ⟨s, hs, rfl⟩
          exact sub_le_sub_right (csInf_le hSB (hST s hs)) _
        linarith only [hAux]
    · apply le_csInf ⟨f r, hrS⟩
      rintro z ⟨s, hs, rfl⟩
      by_cases hsr : s ≤ r
      · exact (min_le_left _ _).trans (csInf_le hMB ⟨s, hsr, rfl⟩)
      · have hrs : r ≤ s := (lt_of_not_ge hsr).le
        let u : ℝ≥0 := s-r
        have hu : u ≤ t := (tsub_le_iff_right).2 (by simpa only [add_comm] using hs)
        have hu' : r+u = s := add_tsub_cancel_of_le hrs
        have he : f s - f r ∈ T := ⟨u, hu, by rw [hu']⟩
        have hi := csInf_le hTB he
        exact (min_le_right _ _).trans (by linarith only [hi])
  change f (r+t) - min (sInf S) (-x) =
      (f (r+t) - f r) - min (sInf T) (-(f r - min (sInf M) (-x)))
  rw [hInf]
  have hM : f r + min (sInf T) (-(f r - min (sInf M) (-x))) =
      min (f r + sInf T) (min (sInf M) (-x)) := by
    rw [add_min]
    congr 1
    ring
  have heq : min (min (sInf M) (f r + sInf T)) (-x) =
      min (f r + sInf T) (min (sInf M) (-x)) := by
    rw [min_comm (sInf M), min_assoc]
  rw [heq, ← hM]
  ring
