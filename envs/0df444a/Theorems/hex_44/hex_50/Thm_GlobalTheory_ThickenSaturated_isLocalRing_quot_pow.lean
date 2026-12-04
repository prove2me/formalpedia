-- Prove2me | Theorems.hex_44.hex_50.Thm_GlobalTheory_ThickenSaturated_isLocalRing_quot_pow
-- name    : GlobalTheory.ThickenSaturated.isLocalRing_quot_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:40:50.863317+00:00
-- url     : https://prove2.me/theorems/4450bc1c-d61e-5a85-a359-f15dbe845a89
-- title:
--   Thicken Saturated: is Local Ring quot pow
-- statement:
--   The Thicken Saturated construction uses the is Local Ring quot pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/ExistsFiniteLocalLiftOfSaturatedIdeal.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CrystallineOrdinaryIdeals/ExistsFiniteLocalLiftOfSaturatedIdeal.lean#L9-L26

import Mathlib
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_a6.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsLeMemPowOfMulMemPowOfNonZeroDivisorStatement
import Definitions.hex_20.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ModuleFiniteQuotientMaximalPowStatement
import Definitions.hex_db.hex_b3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsFiniteLocalLiftOfSaturatedIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.ThickenSaturated

theorem GlobalTheory.ThickenSaturated.isLocalRing_quot_pow {A : Type} [CommRing A] (m : Ideal A) [hm : m.IsMaximal] (k : ℕ)
    (hk : k ≠ 0) : IsLocalRing (A ⧸ m ^ k) := by sorry
