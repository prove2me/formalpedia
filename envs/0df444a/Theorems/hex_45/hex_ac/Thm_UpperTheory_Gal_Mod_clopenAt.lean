-- Prove2me | Theorems.hex_45.hex_ac.Thm_UpperTheory_Gal_Mod_clopenAt
-- name    : UpperTheory.Gal.Mod.clopenAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T01:26:10.837888+00:00
-- url     : https://prove2.me/theorems/45ac2559-6e95-5a03-be5f-15621547aae1
-- title:
--   Mod: clopen At
-- statement:
--   The Mod construction uses the clopen At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PClopenAt.lean#L66-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PClopenAt.lean#L66-L106

import Definitions.hex_f6.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_ResClosed
import Definitions.hex_c7.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_AllHolds
import Definitions.hex_b5.hex_91.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PClopenAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open UpperTheory.Gal.TranscendenceTraces (gp pt Wt fib IsWt nwt LocNml)
open UpperTheory.Gal.crystallineComparison (resPt twist PtId)
open UpperTheory.Gal UpperTheory.Gal.Mod

theorem UpperTheory.Gal.Mod.clopenAt :
    ResClosed → HensSplit → ClopenAt := by sorry
