-- Prove2me | Theorems.hex_24.hex_49.Thm_FirstPassageLinearTransport_boundedFirstPassage_le
-- name    : FirstPassageLinearTransport.boundedFirstPassage_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:04:40.80049+00:00
-- url     : https://prove2.me/theorems/244919e8-db6b-42bd-9f86-1c584d8e67ec
-- title:
--   First Passage Linear Transport: bounded First Passage le
-- statement:
--   The First Passage Linear Transport construction uses the bounded First Passage le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/Pullback.lean#L55-L59
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/Pullback.lean#L55-L59

import Definitions.hex_f9.hex_30.Def_FirstPassageLinearTransport_BarrierDensity
import Definitions.hex_24.hex_fc.Def_FirstPassageLinearTransport_Transport
import Definitions.hex_37.hex_d3.Def_FirstPassageLinearTransport_Pullback
set_option autoImplicit true
open FirstPassageLinearTransport
open scoped Real
noncomputable section

theorem FirstPassageLinearTransport.boundedFirstPassage_le {Y H n : ℕ}
    (h : ∃ k : ℕ, k ≤ H ∧ orbit k n ≤ Y) :
    boundedFirstPassage Y H n ≤ H := by sorry
