-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianPathKernelRestartV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T21:24:30.744358+00:00
-- url     : https://prove2.me/submissions/c1837cd1-c615-44a9-92ed-43ba854e3458

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
set_option autoImplicit false
open Set
open scoped NNReal
open Kyprianou.Ch09.B1

/-- Exact source running-maximum restart from the current drawdown.
The two closed intervals overlap at the restart point, which causes no
change in the supremum. -/
theorem solution
    (f : ℝ≥0 → ℝ) (x : ℝ) (s t : ℝ≥0)
    (hB : ∀ b : ℝ≥0, BddAbove (f '' Icc 0 b)) :
    max x (pathSupAt (fun u (_ : Unit) => f u) (↑(s+t) : WithTop ℝ≥0) ()) =
      f s + max
        (max x (pathSupAt (fun u (_ : Unit) => f u) (↑s : WithTop ℝ≥0) ()) - f s)
        (pathSupAt (fun u (_ : Unit) => f (s+u) - f s) (↑t : WithTop ℝ≥0) ()) := by
  have hset (a : ℝ≥0) :
      {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ (a : WithTop ℝ≥0)} = Icc 0 a := by
    ext u
    constructor
    · intro h
      exact ⟨bot_le, WithTop.coe_le_coe.mp h⟩
    · intro h
      exact WithTop.coe_le_coe.mpr h.2
  simp only [pathSupAt, hset]
  let A := f '' Icc 0 s
  let B := (fun u : ℝ≥0 => f (s + u)) '' Icc 0 t
  let D := (fun u : ℝ≥0 => f (s + u) - f s) '' Icc 0 t
  have he : f '' Icc 0 (s + t) = A ∪ B := by
    ext y
    constructor
    · rintro ⟨u, ⟨_, hu⟩, rfl⟩
      rcases le_or_gt u s with h | h
      · exact Or.inl ⟨u, ⟨bot_le, h⟩, rfl⟩
      · have h' : u - s ≤ t := (tsub_le_iff_right).2 (by simpa [add_comm] using hu)
        exact Or.inr ⟨u-s, ⟨bot_le, h'⟩, by
          change f (s + (u - s)) = f u
          rw [add_tsub_cancel_of_le h.le]⟩
    · rintro (⟨u, ⟨_, hu⟩, rfl⟩ | ⟨u, ⟨_, hu⟩, rfl⟩)
      · exact ⟨u, ⟨bot_le, hu.trans (le_add_of_nonneg_right (show (0 : ℝ≥0) ≤ t from bot_le))⟩, rfl⟩
      · exact ⟨s + u, ⟨bot_le, add_le_add_right hu s⟩, rfl⟩
  have hAa : BddAbove A := hB s
  have hAn : A.Nonempty := ⟨f 0, 0, ⟨bot_le, bot_le⟩, rfl⟩
  have hBa : BddAbove B := (hB (s+t)).mono (fun y hy => by
    rw [he]
    exact Or.inr hy)
  have hBn : B.Nonempty := ⟨f (s+0), 0, ⟨bot_le, bot_le⟩, rfl⟩
  have hDn : D.Nonempty := ⟨f (s+0) - f s, 0, ⟨bot_le, bot_le⟩, rfl⟩
  have hDu : ∀ y ∈ D, y ≤ sSup B - f s := by
    rintro _ ⟨u, hu, rfl⟩
    exact sub_le_sub_right (le_csSup hBa ⟨u, hu, rfl⟩) _
  have hDa : BddAbove D := ⟨_, hDu⟩
  have hShift : sSup B = f s + sSup D := by
    apply le_antisymm
    · apply csSup_le hBn
      rintro _ ⟨u, hu, rfl⟩
      have h := le_csSup hDa ⟨u, hu, rfl⟩
      change f (s + u) - f s ≤ sSup D at h
      linarith
    · have h := csSup_le hDn hDu
      linarith
  rw [he, csSup_union hAa hAn hBa hBn, hShift]
  change max x (max (sSup A) (f s + sSup D)) =
    f s + max (max x (sSup A) - f s) (sSup D)
  rw [add_max, show f s + (max x (sSup A) - f s) = max x (sSup A) by ring, max_assoc]
