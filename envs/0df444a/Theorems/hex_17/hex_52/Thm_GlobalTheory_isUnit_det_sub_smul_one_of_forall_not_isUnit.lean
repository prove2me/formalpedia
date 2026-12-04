-- Prove2me | Theorems.hex_17.hex_52.Thm_GlobalTheory_isUnit_det_sub_smul_one_of_forall_not_isUnit
-- name    : GlobalTheory.isUnit_det_sub_smul_one_of_forall_not_isUnit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:44:14.014093+00:00
-- url     : https://prove2.me/theorems/17522dea-4868-54a5-852f-63e1de2cf505
-- title:
--   Global Theory: is Unit det sub smul one of forall not is Unit
-- statement:
--   The Global Theory construction uses the is Unit det sub smul one of forall not is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/ExistsGLConjEqDiagonalOfCharpolyEqProd.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/ExistsGLConjEqDiagonalOfCharpolyEqProd.lean#L8-L22

import Mathlib
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_f6.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsGLConjEqDiagonalOfCharpolyEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory

theorem GlobalTheory.isUnit_det_sub_smul_one_of_forall_not_isUnit {C : Type} [CommRing C] [IsLocalRing C]
    {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n C) (hQ : ∀ i j, ¬ IsUnit (Q i j))
    (c : C) (hc : IsUnit c) : IsUnit (Q - c • (1 : Matrix n n C)).det := by sorry
