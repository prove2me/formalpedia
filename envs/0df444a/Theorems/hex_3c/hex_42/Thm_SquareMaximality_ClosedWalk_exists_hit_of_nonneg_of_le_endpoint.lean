-- Prove2me | Theorems.hex_3c.hex_42.Thm_SquareMaximality_ClosedWalk_exists_hit_of_nonneg_of_le_endpoint
-- name    : SquareMaximality.ClosedWalk.exists_hit_of_nonneg_of_le_endpoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:24:43.794339+00:00
-- url     : https://prove2.me/theorems/3c425b09-5c6f-58bc-92f6-50b98d3449e3
-- title:
--   Closed Walk: exists hit of nonneg of le endpoint
-- statement:
--   A nearest-neighbour path from zero to a level at least `k ≥ 0` visits `k`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L31-L55
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L31-L55

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.exists_hit_of_nonneg_of_le_endpoint {n : ℕ} (γ : OneWord n) (k : ℤ)
    (hk : 0 ≤ k) (hle : k ≤ oneEndpoint γ) :
    ∃ t ≤ n, onePosition γ t = k := by sorry
