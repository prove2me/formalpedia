-- Prove2me | Theorems.hex_45.hex_ac.Thm_UpperTheory_Gal_productCup_of_system_sysBasic_of
-- name    : UpperTheory.Gal.productCup_of_system.sysBasic_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T01:33:53.845819+00:00
-- url     : https://prove2.me/theorems/45acf5b5-2aa0-5e88-aa37-0c044ba63f7b
-- title:
--   product Cup of system: sys Basic of
-- statement:
--   The product Cup of system construction uses the sys Basic of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PSysBasic.lean#L123-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PSysBasic.lean#L123-L210

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_1e.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PSysBasic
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

theorem UpperTheory.Gal.productCup_of_system.sysBasic_of :
    WdUni → WdBasic → SysBasic := by sorry
