-- Prove2me | solution 1 for Sublemma.MO.mo_408581
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T02:47:01.134569+00:00
-- url     : https://prove2.me/submissions/90e8f315-9e7b-4404-94c9-f68381474981

import Mathlib
import Definitions.hex_f5.hex_88.Def_Sublemma_Rem_mo_408581

set_option autoImplicit false

open Problem

open Problem in
theorem solution : ∀ k x : ℕ, 1 ≤ k → k ≤ 7 → x ≤ 8 → r k x = D k x := by
  have key : ∀ k ∈ Finset.Icc 1 7, ∀ x ∈ Finset.range 9, r k x = D k x := by
    decide +kernel
  intro k x h1 h7 h8
  exact key k (Finset.mem_Icc.2 ⟨h1, h7⟩) x (Finset.mem_range.2 (by omega))
