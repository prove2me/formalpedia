-- Prove2me | Theorems.hex_28.hex_72.Thm_UpperTheory_Gal_TranscendenceTraces_nwtOpen_of
-- name    : UpperTheory.Gal.TranscendenceTraces.nwtOpen_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:37:14.249453+00:00
-- url     : https://prove2.me/theorems/2872f8e5-a0d2-5cfa-84c3-9d4adf133b85
-- title:
--   Transcendence Traces: nwt Open of
-- statement:
--   The Transcendence Traces construction uses the nwt Open of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PNwtOpen.lean#L6-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TranscendenceTraces/PNwtOpen.lean#L6-L18

import Mathlib
import Definitions.hex_0c.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_IsolateSpec
import Definitions.hex_74.hex_c1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_PNwtOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Gal.TranscendenceTraces

theorem UpperTheory.Gal.TranscendenceTraces.nwtOpen_of :
    WtBC → MultBC → GenBasic → NwtOpen := by sorry
