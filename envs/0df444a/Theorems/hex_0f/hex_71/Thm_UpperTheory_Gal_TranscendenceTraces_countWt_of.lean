-- Prove2me | Theorems.hex_0f.hex_71.Thm_UpperTheory_Gal_TranscendenceTraces_countWt_of
-- name    : UpperTheory.Gal.TranscendenceTraces.countWt_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:37:21.916814+00:00
-- url     : https://prove2.me/theorems/0f71c6e3-96e1-5c3f-96ad-07ff0cbf4883
-- title:
--   Transcendence Traces: count Wt of
-- statement:
--   The Transcendence Traces construction uses the count Wt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PCountWt.lean#L65-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PCountWt.lean#L65-L113

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_6f.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PCountWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces

theorem UpperTheory.Gal.TranscendenceTraces.countWt_of :
    PtEx → PtLift → FibFin → CountWt := by sorry
