-- Prove2me | Theorems.hex_37.hex_30.Thm_GlobalTheory_T_isNarrowRayClassLFunction_top_wideIndicator_iff
-- name    : GlobalTheory.T.isNarrowRayClassLFunction_top_wideIndicator_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:41:17.955314+00:00
-- url     : https://prove2.me/theorems/37301ab2-115d-5f78-b321-05751c218392
-- title:
--   T: is Narrow Ray Class LFunction top wide Indicator iff
-- statement:
--   The T construction uses the is Narrow Ray Class LFunction top wide Indicator iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNarrowRayClassLFunctionTopWideIndicatorIffStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNarrowRayClassLFunctionTopWideIndicatorIffStatement.lean#L10-L11

import Mathlib
import Definitions.hex_67.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNarrowRayClassLFunctionTopWideIndicatorIff
import Mathlib
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateWideInd
import Definitions.hex_7d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNarrowRayClassLFunctionTopWideIndicatorIffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.IndefiniteRowSideFullHecke.ZetaValueIdeals GlobalTheory.ZetaDenom
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isNarrowRayClassLFunction_top_wideIndicator_iff : ∀ {F : Type} [Field F] [NumberField F] (C : ClassGroup (𝓞 F)) (Z : ℂ → ℂ), IsRayL (⊤ : Ideal (𝓞 F)) (wideInd C) Z ↔ IsClassZeta C Z := by sorry
