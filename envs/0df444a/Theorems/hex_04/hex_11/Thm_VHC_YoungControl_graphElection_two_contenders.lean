-- Prove2me | Theorems.hex_04.hex_11.Thm_VHC_YoungControl_graphElection_two_contenders
-- name    : VHC.YoungControl.graphElection_two_contenders
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:25:23.067268+00:00
-- url     : https://prove2.me/theorems/04113399-8a4d-581a-b64d-2fcc3fdd464f
-- title:
--   The explicit graph election is decided by two Young scores
-- statement:
--   For any subelectorate of at least two potential voters in the explicit construction, the preferred candidate wins exactly when its Young score is at least two and at least the score of its designated rival.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, Theorems 9 and 10, https://arxiv.org/abs/1811.05438. This implementation adds explicit ballot-balance and neighbor-test candidates, private singleton tests, and cyclic padding.

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
open VHC VHC.YoungControl

theorem VHC.YoungControl.graphElection_two_contenders (V U : List ℕ) (E : List (ℕ × ℕ)) (k v : ℕ) :
    let (C,R,A,_,_) := graphElection V U E k v
    ∀ B : List (List ℕ), B.Sublist (R++A) → 2 ≤ B.length → ∀ sp sq : ℕ,
      IsYoungScore C.toFinset B 0 sp → IsYoungScore C.toFinset B 1 sq →
      (YoungWinner C.toFinset B 0 ↔ 2 ≤ sp ∧ sq ≤ sp) := by sorry
