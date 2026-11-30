-- Prove2me | Theorems.hex_24.hex_63.Thm_GlobalTheory_T_partialZetaDenominatorExponent_le_of_integral
-- name    : GlobalTheory.T.partialZetaDenominatorExponent_le_of_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:46:28.853449+00:00
-- url     : https://prove2.me/theorems/246326e8-d5a9-5334-a3a2-06da35a1ca5d
-- title:
--   T: partial Zeta Denominator Exponent le of integral
-- statement:
--   The T construction uses the partial Zeta Denominator Exponent le of integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialZetaDenominatorExponentLeOfIntegralStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialZetaDenominatorExponentLeOfIntegralStatement.lean#L10-L12

import Mathlib
import Definitions.hex_8a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenominatorExponentLeOfIntegral
import Mathlib
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateWideInd
import Definitions.hex_96.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenominatorExponentLeOfIntegralStatement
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

theorem GlobalTheory.T.partialZetaDenominatorExponent_le_of_integral : ∀ {F : Type} [Field F] [NumberField F] (z : ClassGroup (𝓞 F) → ℚ) (l a n : ℕ) [Fact l.Prime], 2 ≤ a → 1 ≤ n →
    (∀ C, InZl l (((a ^ n - 1 : ℕ) : ℚ) * z C)) → cE z l ≤ finrank ℚ F * padicValNat l 2 + padicValNat l (a ^ n - 1) := by sorry
