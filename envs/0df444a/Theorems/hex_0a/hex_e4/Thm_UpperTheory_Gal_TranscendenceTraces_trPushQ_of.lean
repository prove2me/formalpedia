-- Prove2me | Theorems.hex_0a.hex_e4.Thm_UpperTheory_Gal_TranscendenceTraces_trPushQ_of
-- name    : UpperTheory.Gal.TranscendenceTraces.trPushQ_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:39:27.055385+00:00
-- url     : https://prove2.me/theorems/0ae4e4f6-af2e-5ff4-a2ba-eb1d03ae1819
-- title:
--   Transcendence Traces: tr Push Q of
-- statement:
--   The Transcendence Traces construction uses the tr Push Q of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/BTrPushQ.lean#L6-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/BTrPushQ.lean#L6-L17

import Mathlib
import Definitions.hex_6a.hex_63.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_TrTransferQ
import Definitions.hex_58.hex_47.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_BTrPushQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces

theorem UpperTheory.Gal.TranscendenceTraces.trPushQ_of :
    TrPush → TrHl → WtPush → TrPushQ := by sorry
