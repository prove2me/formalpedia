-- Prove2me | Theorems.hex_45.hex_c3.Thm_UpperTheory_Gal_TranscendenceTraces_trPush_of
-- name    : UpperTheory.Gal.TranscendenceTraces.trPush_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:37:15.757021+00:00
-- url     : https://prove2.me/theorems/45c39a12-68fe-58dd-8de3-5f1f9a734197
-- title:
--   Transcendence Traces: tr Push of
-- statement:
--   The Transcendence Traces construction uses the tr Push of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PTrPush.lean#L6-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PTrPush.lean#L6-L19

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_2f.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PTrPush
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces

theorem UpperTheory.Gal.TranscendenceTraces.trPush_of :
    TrChar → FamPush → WtPush → RpBasic → RpOp → TrPush := by sorry
