-- Prove2me | Theorems.hex_1a.hex_34.Thm_SquareMaximality_ClosedWalk_oneStepAt_reflectAt
-- name    : SquareMaximality.ClosedWalk.oneStepAt_reflectAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:20:41.04386+00:00
-- url     : https://prove2.me/theorems/1a348bbc-ce10-5a20-af28-8cca96db5606
-- title:
--   Closed Walk: one Step At reflect At
-- statement:
--   The Closed Walk construction uses the one Step At reflect At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Reflection.lean#L37-L44
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Reflection.lean#L37-L44

import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.oneStepAt_reflectAt {n σ j : ℕ} (γ : OneWord n) :
    oneStepAt (reflectAt σ γ) j =
      if j < σ then oneStepAt γ j else -oneStepAt γ j := by sorry
