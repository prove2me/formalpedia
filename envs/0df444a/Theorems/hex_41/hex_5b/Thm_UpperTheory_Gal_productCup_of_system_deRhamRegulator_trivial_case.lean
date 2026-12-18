-- Prove2me | Theorems.hex_41.hex_5b.Thm_UpperTheory_Gal_productCup_of_system_deRhamRegulator_trivial_case
-- name    : UpperTheory.Gal.productCup_of_system.deRhamRegulator_trivial_case
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:58:35.494604+00:00
-- url     : https://prove2.me/theorems/415b09f1-894d-5062-bcb2-0d98f2033a11
-- title:
--   product Cup of system: de Rham Regulator trivial case
-- statement:
--   The product Cup of system construction uses the de Rham Regulator trivial case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/DeRhamRegulatorTrivialCase.lean#L204-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/DeRhamRegulatorTrivialCase.lean#L204-L262

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_e1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAffineOpenRingPolynomialEquivStatement
import Definitions.hex_49.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStandardOpenCoordinateRingIffLocalizationCharStatement
import Definitions.hex_96.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DeRhamRegulatorTrivialCase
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

theorem UpperTheory.Gal.productCup_of_system.deRhamRegulator_trivial_case :
    Reg0 := by sorry
