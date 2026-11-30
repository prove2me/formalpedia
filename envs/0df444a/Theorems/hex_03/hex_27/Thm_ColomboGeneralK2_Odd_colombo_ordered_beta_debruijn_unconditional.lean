-- Prove2me | Theorems.hex_03.hex_27.Thm_ColomboGeneralK2_Odd_colombo_ordered_beta_debruijn_unconditional
-- name    : ColomboGeneralK2.Odd.colombo_ordered_beta_debruijn_unconditional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:36:10.170107+00:00
-- url     : https://prove2.me/theorems/0327c580-415e-485d-a3de-f43038111013
-- title:
--   Odd: colombo ordered beta debruijn unconditional
-- statement:
--   The Beta-column integrability proof discharges the specialization's
--   only analytic premise.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBetaDeBruijn.lean#L164-L170
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBetaDeBruijn.lean#L164-L170

import Definitions.hex_5d.hex_89.Def_ColomboGeneralK2_OddBetaIntegral
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_ae.hex_f7.Def_ColomboGeneralK2_OddBetaDeBruijn
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.Odd.colombo_ordered_beta_debruijn_unconditional {m : Nat} (r : Nat)
    (x : Fin (2 * m) → Real) :
    groupingSign m * recursivePf m (powerDifference x (2 * r + 1)) =
      betaConstant r ^ m *
        ∫ t in orderedChamber m,
          (groupedSplitMatrix r x t).det ∂tupleVolume m := by sorry
