-- Prove2me | Theorems.hex_2e.hex_3b.Thm_SquareMaximality_Windows_rightBoundaryRun_subset
-- name    : SquareMaximality.Windows.rightBoundaryRun_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:22.725577+00:00
-- url     : https://prove2.me/theorems/2e3b5dcc-9174-54d0-87dc-49b400f6737b
-- title:
--   Windows: right Boundary Run subset
-- statement:
--   The Windows construction uses the right Boundary Run subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L97-L101
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L97-L101

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows

theorem SquareMaximality.Windows.rightBoundaryRun_subset (L : ℕ) (B : Finset ℕ) :
    rightBoundaryRun L B ⊆ B := by sorry
