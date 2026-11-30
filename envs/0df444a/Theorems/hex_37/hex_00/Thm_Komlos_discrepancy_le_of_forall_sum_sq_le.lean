-- Prove2me | Theorems.hex_37.hex_00.Thm_Komlos_discrepancy_le_of_forall_sum_sq_le
-- name    : Komlos.discrepancy_le_of_forall_sum_sq_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:46:44.106876+00:00
-- url     : https://prove2.me/theorems/37007eff-3b6a-4480-a560-5e035448f970
-- title:
--   Komlos: discrepancy le of forall sum sq le
-- statement:
--   Theorem 1.2, scaled: a real matrix whose columns have Euclidean norm at most `C` has
--   discrepancy at most `36 * C`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Main.lean#L73-L86
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Main.lean#L73-L86

module
public import Definitions.hex_a4.hex_4c.Def_Komlos_Approximation
public import Definitions.hex_b2.hex_d3.Def_Komlos_GridCase
public import Definitions.hex_2d.hex_81.Def_Komlos_Main
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix

theorem Komlos.discrepancy_le_of_forall_sum_sq_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ j, ∑ i, A i j ^ 2 ≤ C ^ 2) :
    discrepancy A ≤ 36 * C := by sorry
