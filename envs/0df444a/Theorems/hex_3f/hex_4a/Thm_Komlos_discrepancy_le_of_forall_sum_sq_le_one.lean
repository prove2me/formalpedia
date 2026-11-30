-- Prove2me | Theorems.hex_3f.hex_4a.Thm_Komlos_discrepancy_le_of_forall_sum_sq_le_one
-- name    : Komlos.discrepancy_le_of_forall_sum_sq_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:43:22.382349+00:00
-- url     : https://prove2.me/theorems/3f4ab0cc-704f-5ab1-a308-25fe5437eb39
-- title:
--   Komlos: discrepancy le of forall sum sq le one
-- statement:
--   Theorem 1.2 (Komlós conjecture, with constant `36`): a real matrix whose columns have
--   Euclidean norm at most `1` has discrepancy at most `36`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Main.lean#L54-L69
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Main.lean#L54-L69

module
public import Definitions.hex_a4.hex_4c.Def_Komlos_Approximation
public import Definitions.hex_b2.hex_d3.Def_Komlos_GridCase
public import Definitions.hex_2d.hex_81.Def_Komlos_Main
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix

theorem Komlos.discrepancy_le_of_forall_sum_sq_le_one {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1) : discrepancy A ≤ 36 := by sorry
