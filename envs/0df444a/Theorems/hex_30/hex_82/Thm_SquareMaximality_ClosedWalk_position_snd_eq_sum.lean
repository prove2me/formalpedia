-- Prove2me | Theorems.hex_30.hex_82.Thm_SquareMaximality_ClosedWalk_position_snd_eq_sum
-- name    : SquareMaximality.ClosedWalk.position_snd_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:30:57.762067+00:00
-- url     : https://prove2.me/theorems/3082070a-acee-504c-af6e-b7f25192f63c
-- title:
--   Closed Walk: position snd eq sum
-- statement:
--   The Closed Walk construction uses the position snd eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L65-L67
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/PlaneReflection.lean#L65-L67

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.position_snd_eq_sum {n t : ℕ} (ω : Word n) :
    (position ω t).2 = ∑ j ∈ Finset.range t, (stepAt ω j).2 := by sorry
