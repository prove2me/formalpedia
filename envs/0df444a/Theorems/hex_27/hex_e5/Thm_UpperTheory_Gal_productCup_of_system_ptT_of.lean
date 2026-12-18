-- Prove2me | Theorems.hex_27.hex_e5.Thm_UpperTheory_Gal_productCup_of_system_ptT_of
-- name    : UpperTheory.Gal.productCup_of_system.ptT_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:07:16.491878+00:00
-- url     : https://prove2.me/theorems/27e5de08-1834-5507-a837-d9fcc6e7f6a6
-- title:
--   product Cup of system: pt T of
-- statement:
--   The product Cup of system construction uses the pt T of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ValuationMulBis.lean#L29-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/ValuationMulBis.lean#L29-L76

import Mathlib
import Definitions.hex_11.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ResidueOfTraceIsFiberSum
import Definitions.hex_a9.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_ValuationMulBis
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

theorem UpperTheory.Gal.productCup_of_system.ptT_of :
    LocEq → ValBasic → RYBasic → PtT := by sorry
