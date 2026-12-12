-- Prove2me | solution 1 for HarmonicFrameUncertainty.sorted_head_ge_all
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:43:52.507223+00:00
-- url     : https://prove2.me/submissions/9c7541a9-fed2-4bf6-9e99-414332d48f8a

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution :
    ∀ {a : Nat} {xs : List Nat}, IsSortedDesc (a :: xs) → ∀ x ∈ xs, x ≤ a
  | _, [], _, _, h => nomatch h
  | a, b :: tl, ⟨hba, htl⟩, x, hx => by
    cases hx with
    | head => exact hba
    | tail _ hmem => exact Nat.le_trans (solution htl x hmem) hba
