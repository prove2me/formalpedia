-- Prove2me | Theorems.hex_1a.hex_77.Thm_Komlos_exists_sign_forall_abs_sum_apply_le
-- name    : Komlos.exists_sign_forall_abs_sum_apply_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:00:33.484849+00:00
-- url     : https://prove2.me/theorems/1a7727e8-a8f6-56c0-9275-6d2e5aca97a3
-- title:
--   Komlos: exists sign forall abs sum apply le
-- statement:
--   The Komlós conjecture, with constant `36`: vectors of Euclidean norm at most `1` admit
--   signs whose signed sum has every coordinate bounded by `36` in absolute value.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Solution.lean#L17-L20
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Solution.lean#L17-L20

import Definitions.hex_5c.hex_17.Def_Komlos
import Definitions.hex_45.hex_65.Def_Komlos_Solution
set_option autoImplicit true
open Hypergraph
open Komlos

theorem Komlos.exists_sign_forall_abs_sum_apply_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → EuclideanSpace ℝ κ) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ k, |(∑ i, ε i • v i) k| ≤ 36 := by sorry
