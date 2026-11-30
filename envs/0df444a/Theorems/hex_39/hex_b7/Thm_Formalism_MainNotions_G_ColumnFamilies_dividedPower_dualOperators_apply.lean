-- Prove2me | Theorems.hex_39.hex_b7.Thm_Formalism_MainNotions_G_ColumnFamilies_dividedPower_dualOperators_apply
-- name    : Formalism.MainNotions.G.ColumnFamilies.dividedPower_dualOperators_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:55:40.763935+00:00
-- url     : https://prove2.me/theorems/39b74dd3-7d36-493f-993e-d7532cea3293
-- title:
--   Column Families: divided Power dual Operators apply
-- statement:
--   The Column Families construction uses the divided Power dual Operators apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DualWeightVectorApplyEqZeroOfNeNeg.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/DualWeightVectorApplyEqZeroOfNeNeg.lean#L26-L29

import Definitions.hex_c0.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_ContragredientIrreducibleGeneratedByHighestWeigh
import Definitions.hex_de.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DualWeightVectorApplyEqZeroOfNeNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.ColumnFamilies.dividedPower_dualOperators_apply (E : GLOps n K V) (a b : Fin n) (k : ℕ) (φ : Module.Dual K V) (x : V) :
    divPowE (dualOps E) a b k φ x = (-1 : K) ^ k * φ (divPowE E a b k x) := by sorry
