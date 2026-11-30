-- Prove2me | Theorems.hex_15.hex_38.Thm_Komlos_discrepancy_le_iff
-- name    : Komlos.discrepancy_le_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:31:36.665252+00:00
-- url     : https://prove2.me/theorems/15385531-62ca-4d08-a2d9-4b65772468f0
-- title:
--   Komlos: discrepancy le iff
-- statement:
--   The discrepancy of `A` is at most `C` exactly when some colouring has discrepancy at most
--   `C`: the infimum over the finitely many colourings is attained.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L104-L111
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L104-L111

module
public import Mathlib
public import Definitions.hex_fe.hex_4c.Def_Komlos_Discrepancy
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix
variable {m n : Type*}
variable [Fintype m] [Fintype n]

theorem Komlos.discrepancy_le_iff {A : Matrix m n ℝ} {C : ℝ} :
    discrepancy A ≤ C ↔ ∃ χ, IsColouring χ ∧ colouringDiscrepancy A χ ≤ C := by sorry
