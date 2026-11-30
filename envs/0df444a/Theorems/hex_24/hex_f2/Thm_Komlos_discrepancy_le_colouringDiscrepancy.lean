-- Prove2me | Theorems.hex_24.hex_f2.Thm_Komlos_discrepancy_le_colouringDiscrepancy
-- name    : Komlos.discrepancy_le_colouringDiscrepancy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:58:04.353407+00:00
-- url     : https://prove2.me/theorems/24f222ff-c650-59e9-a807-b500cace8f76
-- title:
--   Komlos: discrepancy le colouring Discrepancy
-- statement:
--   The Komlos construction uses the discrepancy le colouring Discrepancy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L91-L94
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Discrepancy.lean#L91-L94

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

theorem Komlos.discrepancy_le_colouringDiscrepancy {A : Matrix m n ℝ} {χ : n → ℝ} (hχ : IsColouring χ) :
    discrepancy A ≤ colouringDiscrepancy A χ := by sorry
