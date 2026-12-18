-- Prove2me | Theorems.hex_3f.hex_59.Thm_UpperTheory_Gal_productCup_of_system_zCol_of
-- name    : UpperTheory.Gal.productCup_of_system.zCol_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:53:30.153491+00:00
-- url     : https://prove2.me/theorems/3f59998d-d11d-53df-b43b-e19874493d11
-- title:
--   product Cup of system: z Col of
-- statement:
--   The product Cup of system construction uses the z Col of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/MinorsCocycle.lean#L191-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/MinorsCocycle.lean#L191-L253

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_42.hex_0a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_MinorsCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct
set_option autoImplicit false

theorem UpperTheory.Gal.productCup_of_system.zCol_of :
    IdIJ → ColZ → KoszulCocycleExistsWithPrescribedComponent → KoszulBoundaryOfComponentMemIdeal → KSub → RS → ThMu → ThMuLat → MuSpan → KapInd → ActsLin → SysOk → GoodZ → WdBasic → WdUni → ZCol := by sorry
