-- Prove2me | Theorems.hex_0f.hex_9d.Thm_SquareMaximality_ClosedWalk_firstHit_eq_of_hit_of_minimal
-- name    : SquareMaximality.ClosedWalk.firstHit_eq_of_hit_of_minimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:24:43.897385+00:00
-- url     : https://prove2.me/theorems/0f9db448-1851-5a33-8eed-3156c1ad4dbf
-- title:
--   Closed Walk: first Hit eq of hit of minimal
-- statement:
--   The Closed Walk construction uses the first Hit eq of hit of minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L91-L98
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/FirstHit.lean#L91-L98

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.firstHit_eq_of_hit_of_minimal {n σ : ℕ} (γ : OneWord n) (k : ℤ)
    (hk : k ∈ oneVisited γ) (hσ : σ ≤ n) (hhit : onePosition γ σ = k)
    (hmin : ∀ t < σ, onePosition γ t ≠ k) : firstHit γ k hk = σ := by sorry
