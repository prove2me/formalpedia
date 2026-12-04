-- Prove2me | Theorems.hex_0d.hex_a8.Thm_VHC_YoungControl_clone_cross_preference
-- name    : VHC.YoungControl.clone_cross_preference
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:31:18.702311+00:00
-- url     : https://prove2.me/theorems/0da8c1ae-3a87-5981-9904-1326e46c98f6
-- title:
--   Cloning preserves preferences between different logical candidates
-- statement:
--   For two distinct logical candidates and any choice of a physical clone from each block, every expanded ballot ranks the clones in the same pairwise order as the logical ballot ranks their owners. The result applies to arbitrary logical lists, including repeated or omitted names.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, Theorems 9 and 10, https://arxiv.org/abs/1811.05438. This implementation adds explicit ballot-balance and neighbor-test candidates, private singleton tests, and cyclic padding.

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
open VHC VHC.YoungControl

theorem VHC.YoungControl.clone_cross_preference {N s a b x y : ℕ} (hN : 0<N) (hab : a ≠ b)
    (hx : x ∈ cloneBlock N s a) (hy : y ∈ cloneBlock N s b) (r : List ℕ) :
    Prefers (r.flatMap (cloneBlock N s)) x y ↔ Prefers r a b := by sorry
