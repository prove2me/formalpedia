-- Prove2me | Theorems.hex_1c.hex_34.Thm_SquareMaximality_Windows_one_dimensional_window_runs
-- name    : SquareMaximality.Windows.one_dimensional_window_runs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:51.553732+00:00
-- url     : https://prove2.me/theorems/1c3408f5-a77c-5610-be64-3f7f27f51294
-- title:
--   Windows: one dimensional window runs
-- statement:
--   The same theorem stated using the finite family of interval components itself.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L312-L316
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Windows.lean#L312-L316

import Mathlib
import Definitions.hex_3b.hex_e6.Def_SquareMaximality_Windows
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Windows

theorem SquareMaximality.Windows.one_dimensional_window_runs (L p : ℕ) (B : Finset ℕ)
    (hB : B ⊆ line L) (hp : p ≤ L) :
    (meetingWindowStarts L p B).card ≤ B.card + p * (internalRuns L B).card := by sorry
