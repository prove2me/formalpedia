-- Prove2me | Theorems.hex_16.hex_f6.Thm_SquareMaximality_ClosedWalk_onePosition_firstHit
-- name    : SquareMaximality.ClosedWalk.onePosition_firstHit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:24:46.875387+00:00
-- url     : https://prove2.me/theorems/16f6c9d3-47a4-5735-9e38-8c6bb251d6a8
-- title:
--   Closed Walk: one Position first Hit
-- statement:
--   The Closed Walk construction uses the one Position first Hit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L82-L84
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L82-L84

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.onePosition_firstHit {n : ℕ} (γ : OneWord n) (k : ℤ)
    (hk : k ∈ oneVisited γ) : onePosition γ (firstHit γ k hk) = k := by sorry
