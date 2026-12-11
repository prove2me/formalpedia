-- Prove2me | solution 1 for WignerMomentMagic.pairwiseXDiffSq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:52:49.796309+00:00
-- url     : https://prove2.me/submissions/089bbc4d-64ec-49b0-96f5-eb65fff1cb9e

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Theorems.hex_a5.hex_e0.Thm_WignerMomentMagic_sq_nonneg

open WignerMomentMagic

theorem solution (y : Int) (hy : 0 ≤ y) (xs : List Int) (hxs : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ pairwiseXDiffSq y xs := by
  induction xs with
  | nil => simp [pairwiseXDiffSq]
  | cons x xs ih =>
    simp only [pairwiseXDiffSq]
    have hx := hxs x List.mem_cons_self
    have hrest := ih (fun z hz => hxs z (List.mem_cons_of_mem x hz))
    have h1 := Int.mul_nonneg (Int.mul_nonneg hy hx) (sq_nonneg (y - x))
    omega
