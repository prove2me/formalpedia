-- Prove2me | solution 1 for Sublemma.MO.mo_201549
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:40:53.629564+00:00
-- url     : https://prove2.me/submissions/312c9c32-da92-47c7-868d-15b363e5aabe

import Mathlib
import Definitions.hex_bc.hex_8f.Def_Sublemma_Rem_mo_201549

set_option autoImplicit false

open Problem

open Problem

theorem solution : ∀ k ∈ ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ),
    ∀ h1 ∈ Finset.Ico 1 k, ∀ h2 ∈ Finset.Ico 1 k,
      (dedekind h1 k = dedekind h2 k ↔ (h1 ≡ h2 [MOD k] ∨ h1 * h2 ≡ 1 [MOD k])) := by
  decide +kernel
