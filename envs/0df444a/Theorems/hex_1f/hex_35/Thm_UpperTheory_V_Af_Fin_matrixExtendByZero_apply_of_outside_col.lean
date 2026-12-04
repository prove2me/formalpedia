-- Prove2me | Theorems.hex_1f.hex_35.Thm_UpperTheory_V_Af_Fin_matrixExtendByZero_apply_of_outside_col
-- name    : UpperTheory.V.Af.Fin.matrixExtendByZero_apply_of_outside_col
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:19:17.345481+00:00
-- url     : https://prove2.me/theorems/1f3512b1-4234-5a06-915d-2e2876e0438a
-- title:
--   Fin: matrix Extend By Zero apply of outside col
-- statement:
--   The Fin construction uses the matrix Extend By Zero apply of outside col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FormsFiniteness/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FormsFiniteness/OrderedCechToCatCochainsOneApplyValueAtSubset.lean#L46-L47

import Definitions.hex_ba.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_FormsFiniteAlt
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_ba.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_OrderedCechToCatCochainsOneApplyValueAtSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding Matrix GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Fin
attribute [local instance 100] LieRing.ofAssociativeRing
variable {a n : ℕ} (e : Fin a ↪ Fin n) (R : Type) [CommRing R]
variable {R}

theorem UpperTheory.V.Af.Fin.matrixExtendByZero_apply_of_outside_col (X : Matrix (Fin a) (Fin a) R) (i : Fin n) {j : Fin n} (hj : ∀ k, j ≠ e k) : ext0 e X i j = 0 := by sorry
