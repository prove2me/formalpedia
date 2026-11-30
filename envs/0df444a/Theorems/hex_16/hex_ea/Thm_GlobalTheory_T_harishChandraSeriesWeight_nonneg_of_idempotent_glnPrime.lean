-- Prove2me | Theorems.hex_16.hex_ea.Thm_GlobalTheory_T_harishChandraSeriesWeight_nonneg_of_idempotent_glnPrime
-- name    : GlobalTheory.T.harishChandraSeriesWeight_nonneg_of_idempotent_glnPrime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:25:10.804498+00:00
-- url     : https://prove2.me/theorems/16ea8395-44f1-5ba6-9394-0dc248a81877
-- title:
--   T: harish Chandra Series Weight nonneg of idempotent gln Prime
-- statement:
--   The T construction uses the harish Chandra Series Weight nonneg of idempotent gln Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraSeriesWeightNonnegOfIdempotentGlnPrStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraSeriesWeightNonnegOfIdempotentGlnPrStatement.lean#L8-L9

import Mathlib
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesWeightNonnegOfIdempotentGlnPr
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_76.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesWeightNonnegOfIdempotentGlnPrStatement
import Theorems.hex_62.hex_69.Thm_GlobalTheory_Adopt_harishChandraSeriesWeight_nonneg_of_idempotent_glnPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.harishChandraSeriesWeight_nonneg_of_idempotent_glnPrime : ∀ (g : ℕ) [Fact g.Prime] (L : LabelDatum g) (n : ℕ) (a : MonoidAlgebra ℂ (Gn g n)), a * a = a → 0 ≤ (a.coeff 1).re → ∀ f, 0 ≤ wtC L a f := by sorry
