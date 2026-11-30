-- Prove2me | Theorems.hex_19.hex_b8.Thm_ColomboGeneralK2_Odd_orderedChamber_isFundamentalDomain_of_ae_injective
-- name    : ColomboGeneralK2.Odd.orderedChamber_isFundamentalDomain_of_ae_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:35:56.24837+00:00
-- url     : https://prove2.me/theorems/19b8402c-c075-4157-b6f8-35a28dd447c4
-- title:
--   Odd: ordered Chamber is Fundamental Domain of ae injective
-- statement:
--   Once repeated-coordinate tuples are known to be null, the strict ordered
--   chamber is a fundamental domain for coordinate permutations.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L138-L149
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L138-L149

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section

theorem ColomboGeneralK2.Odd.orderedChamber_isFundamentalDomain_of_ae_injective {m : Nat}
    (hae : ∀ᵐ t : Fin m → Real ∂tupleVolume m, Function.Injective t) :
    IsFundamentalDomain (Equiv.Perm (Fin m)) (orderedChamber m)
      (tupleVolume m) := by sorry
