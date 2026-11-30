-- Prove2me | Theorems.hex_21.hex_77.Thm_Komlos_discrepancy_le_of_forall_sum_sq_le_one_fin
-- name    : Komlos.discrepancy_le_of_forall_sum_sq_le_one_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:53:35.596796+00:00
-- url     : https://prove2.me/theorems/21777566-c588-4eac-8c67-6af8e44b112b
-- title:
--   Komlos: discrepancy le of forall sum sq le one fin
-- statement:
--   Theorem 1.2 for matrices with rows indexed by `Fin d` and columns indexed by `Fin n`.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Main.lean#L31-L50
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Main.lean#L31-L50

module
public import Definitions.hex_a4.hex_4c.Def_Komlos_Approximation
public import Definitions.hex_b2.hex_d3.Def_Komlos_GridCase
public import Definitions.hex_2d.hex_81.Def_Komlos_Main
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix

theorem Komlos.discrepancy_le_of_forall_sum_sq_le_one_fin {d n : ℕ} (A : Matrix (Fin d) (Fin n) ℝ)
    (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1) : discrepancy A ≤ 36 := by sorry
