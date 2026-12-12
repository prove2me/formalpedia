-- Prove2me | solution 1 for ShiftedSemigroupCore.homogMem_dual_forward
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:58:15.35323+00:00
-- url     : https://prove2.me/submissions/a8e865a6-61a8-4207-a64d-d67706c25611

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2
import Theorems.hex_19.hex_4b.Thm_ShiftedSemigroupCore_homogMem_le_mul

open ShiftedSemigroupCore

theorem solution {A : Nat → Prop} {c p x : Nat}
    (hV : ValidShift A c) (h : HomogMem A c p x) :
    HomogMem (dualPred A c) c p (p * c - x) := by
  induction h with
  | zero =>
    simpa using HomogMem.zero
  | @step0 p x hpx ih =>
    have hle : x ≤ p * c := homogMem_le_mul hpx
    have hmul : (p + 1) * c = p * c + c := Nat.succ_mul p c
    have heq : (p + 1) * c - x = (p * c - x) + c := by omega
    rw [heq]
    exact HomogMem.stepA (Or.inl rfl) (Nat.le_refl c) ih
  | @stepA p x a ha hac hpx ih =>
    have hle : x ≤ p * c := homogMem_le_mul hpx
    have hb := hV.hbound a ha
    have hmul : (p + 1) * c = p * c + c := Nat.succ_mul p c
    by_cases hca : a = c
    · rw [hca]
      have heq : (p + 1) * c - (x + c) = p * c - x := by omega
      rw [heq]
      exact HomogMem.step0 ih
    · have heq : (p + 1) * c - (x + a) = (p * c - x) + (c - a) := by omega
      rw [heq]
      have hda : dualPred A c (c - a) := by
        right
        refine ⟨by omega, by omega, ?_⟩
        have hsub : c - (c - a) = a := by omega
        rw [hsub]
        exact ha
      exact HomogMem.stepA hda (by omega) ih
