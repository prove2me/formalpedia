-- Prove2me | Theorems.hex_34.hex_f3.Thm_ColomboGeneralK2_Odd_orderedChamber_debruijn
-- name    : ColomboGeneralK2.Odd.orderedChamber_debruijn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:32:28.526988+00:00
-- url     : https://prove2.me/theorems/34f30134-d1f0-52e8-9bc8-a1482aa93661
-- title:
--   Odd: ordered Chamber debruijn
-- statement:
--   Full labelled de Bruijn plus permutation invariance removes the
--   factorial and leaves exactly the strict ordered chamber.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBetaDeBruijn.lean#L72-L120
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBetaDeBruijn.lean#L72-L120

import Definitions.hex_5d.hex_89.Def_ColomboGeneralK2_OddBetaIntegral
import Definitions.hex_62.hex_ea.Def_ColomboGeneralK2_OddDeBruijnIntegral
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_ae.hex_f7.Def_ColomboGeneralK2_OddBetaDeBruijn
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators
noncomputable section

theorem ColomboGeneralK2.Odd.orderedChamber_debruijn {m : Nat}
    (Z : Real → Fin (2 * m) → Fin 2 → Real)
    (hZ : PairIntegrable volume Z) :
    groupingSign m *
        recursivePf m (fun i j ↦ ∫ t, pairWedge Z t i j) =
      ∫ t in orderedChamber m,
        (groupedPairMatrix Z t).det ∂tupleVolume m := by sorry
