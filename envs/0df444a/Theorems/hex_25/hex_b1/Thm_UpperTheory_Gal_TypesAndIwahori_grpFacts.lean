-- Prove2me | Theorems.hex_25.hex_b1.Thm_UpperTheory_Gal_TypesAndIwahori_grpFacts
-- name    : UpperTheory.Gal.TypesAndIwahori.grpFacts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:58:19.243853+00:00
-- url     : https://prove2.me/theorems/25b15767-0ef5-5275-98fa-20db139e6ec1
-- title:
--   Types And Iwahori: grp Facts
-- statement:
--   The Types And Iwahori construction uses the grp Facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IwahoriTypeSupport/GrpFacts.lean#L10-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IwahoriTypeSupport/GrpFacts.lean#L10-L52

import Mathlib
import Definitions.hex_78.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_TorusScalar
import Definitions.hex_be.hex_85.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_GrpFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix UpperTheory.Gal.TypesAndIwahori

theorem UpperTheory.Gal.TypesAndIwahori.grpFacts :
    UpperTheory.Gal.TypesAndIwahori.GrpFacts := by sorry
