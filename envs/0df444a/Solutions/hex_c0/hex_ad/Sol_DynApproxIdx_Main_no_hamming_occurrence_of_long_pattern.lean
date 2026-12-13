-- Prove2me | solution 1 for DynApproxIdx.Main.no_hamming_occurrence_of_long_pattern
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T14:46:52.990776+00:00
-- url     : https://prove2.me/submissions/9377f304-d5b0-4fc6-a217-f4dc9e10db75

import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index

theorem solution : ∀ (k : ℕ) (P T : List ℕ), T.length < P.length →
    DynApproxIdx.Main.OccH k P T = ∅ := by
  intro k P T h
  ext i
  constructor
  · intro hi
    rcases hi with ⟨hspan, _⟩
    omega
  · simp
