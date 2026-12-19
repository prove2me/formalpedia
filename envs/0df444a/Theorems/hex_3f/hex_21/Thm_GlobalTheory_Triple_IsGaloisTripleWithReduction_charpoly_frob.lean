-- Prove2me | Theorems.hex_3f.hex_21.Thm_GlobalTheory_Triple_IsGaloisTripleWithReduction_charpoly_frob
-- name    : GlobalTheory.Triple.IsGaloisTripleWithReduction.charpoly_frob
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T17:19:32.078471+00:00
-- url     : https://prove2.me/theorems/3f216683-4828-5bf4-b616-41df55e1260b
-- title:
--   Is Galois Triple With Reduction: charpoly frob
-- statement:
--   The Is Galois Triple With Reduction construction uses the charpoly frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AlIsTripleWithcharpolyFrob.lean#L3-L3
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/AlIsTripleWithcharpolyFrob.lean#L3-L3

import Definitions.hex_eb.hex_7f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SGalRead
import Definitions.hex_80.hex_49.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_AlIsTripleWithcharpolyFrob
import Theorems.hex_34.hex_1d.Thm_GlobalTheory_Triple_IsGaloisTripleWithReduction_charpoly_frob_of_isTriple
import Theorems.hex_f8.hex_9b.Thm_GlobalTheory_Triple_IsTripleWith_charpoly_frob
import Theorems.hex_b2.hex_12.Thm_GlobalTheory_Triple_IsTripleWith_charpoly_frob_of_isTriple

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem GlobalTheory.Triple.IsGaloisTripleWithReduction.charpoly_frob : type_of% (@GlobalTheory.Triple.IsGaloisTripleWithReduction.charpoly_frob_of_isTriple) := by sorry
