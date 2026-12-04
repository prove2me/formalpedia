-- Prove2me | Theorems.hex_0f.hex_e2.Thm_VHC_YoungControl_two_contenders
-- name    : VHC.YoungControl.two_contenders
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:18:37.22233+00:00
-- url     : https://prove2.me/theorems/0fe2503a-2c03-5ab4-aa99-42f934cb49c8
-- title:
--   A Young election with two uncapped candidates
-- statement:
--   Suppose every voter gives a complete ranking, at least two voters remain, p and q have Young scores sp,sq, and each other candidate weakly wins only on subelectorates of size at most two. Then p is a Young winner if and only if sp is at least two and sp is at least sq.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, Theorems 9 and 10, https://arxiv.org/abs/1811.05438. This implementation adds explicit ballot-balance and neighbor-test candidates, private singleton tests, and cyclic padding.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
open VHC

theorem VHC.YoungControl.two_contenders {C : Finset ℕ} {V : List (List ℕ)} {p q sp sq : ℕ}
    (hr : CompleteVotes C V) (hv : 2 ≤ V.length)
    (hsp : IsYoungScore C V p sp) (hsq : IsYoungScore C V q sq)
    (hcap : ∀ d ∈ C, d ≠ p → d ≠ q → ∀ W, W.Sublist V →
      WeakCondorcet C W d → W.length ≤ 2) :
    YoungWinner C V p ↔ 2 ≤ sp ∧ sq ≤ sp := by sorry
