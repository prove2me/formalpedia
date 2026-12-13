-- Prove2me | solution 1 for Lyu2026GHZDepth.Ystar_le_covVal
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:25:16.212388+00:00
-- url     : https://prove2.me/submissions/6f5ec05d-13cc-4f72-b4f7-f307c10cfc17

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib
open Lyu2026GHZDepth

open Finset

theorem solution {N k : ℕ} {y : Finset (Fin N) → ℝ} (hy : IsCovering N k y) :
    Ystar N k ≤ covVal N y := by
  unfold Ystar
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact Finset.sum_nonneg (fun A _ => hz.1 A)
  · exact ⟨y, hy, rfl⟩


