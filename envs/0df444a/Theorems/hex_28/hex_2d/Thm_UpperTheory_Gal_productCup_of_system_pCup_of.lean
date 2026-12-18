-- Prove2me | Theorems.hex_28.hex_2d.Thm_UpperTheory_Gal_productCup_of_system_pCup_of
-- name    : UpperTheory.Gal.productCup_of_system.pCup_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T02:00:12.859538+00:00
-- url     : https://prove2.me/theorems/282d5621-f21c-52cd-b055-45aab0dd7175
-- title:
--   product Cup of system: p Cup of
-- statement:
--   The product Cup of system construction uses the p Cup of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ProductCupOfSystem.lean#L142-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ProductCupOfSystem.lean#L142-L287

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_88.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedDualRegularFormsFiniteCoverStatement
import Definitions.hex_e6.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ProductCupOfSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 GlobalTheory.W1.Lef UpperTheory.Gal.productCup_of_system
open scoped TensorProduct

theorem UpperTheory.Gal.productCup_of_system.pCup_of :
    RCup → SysBasic → SysOk → ActsLin → GoodZ → PCup := by sorry
