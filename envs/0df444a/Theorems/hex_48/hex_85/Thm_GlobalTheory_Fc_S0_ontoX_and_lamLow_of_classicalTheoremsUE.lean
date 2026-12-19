-- Prove2me | Theorems.hex_48.hex_85.Thm_GlobalTheory_Fc_S0_ontoX_and_lamLow_of_classicalTheoremsUE
-- name    : GlobalTheory.Fc.S0.ontoX_and_lamLow_of_classicalTheoremsUE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T13:44:30.335397+00:00
-- url     : https://prove2.me/theorems/4885458c-e264-5757-b015-41e3ad51bf90
-- title:
--   S0: onto X and lam Low of classical Theorems UE
-- statement:
--   The S0 construction uses the onto X and lam Low of classical Theorems UE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OntoXAndLamLowOfPublishedUE.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OntoXAndLamLowOfPublishedUE.lean#L12-L25

import Mathlib
import Definitions.hex_95.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BhattScholzeCrystallineLattices
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GeometricWeakTiesOfStrong
import Definitions.hex_5e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamLowOfPublished
import Definitions.hex_2a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PublishedInputsImplyGalois
import Definitions.hex_fb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLanglandsOfHyp
import Definitions.hex_aa.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesisBundleConversions
import Definitions.hex_a2.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OntoXAndLamLowOfPublishedUE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.S0

theorem GlobalTheory.Fc.S0.ontoX_and_lamLow_of_classicalTheoremsUE :
    S0.HypothesesUE → GlobalTheory.BigOn.OntoX ∧ GlobalTheory.BigTop.LamLow := by sorry
