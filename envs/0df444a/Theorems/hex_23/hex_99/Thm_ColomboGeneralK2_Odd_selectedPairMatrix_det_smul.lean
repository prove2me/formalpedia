-- Prove2me | Theorems.hex_23.hex_99.Thm_ColomboGeneralK2_Odd_selectedPairMatrix_det_smul
-- name    : ColomboGeneralK2.Odd.selectedPairMatrix_det_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:32:22.850951+00:00
-- url     : https://prove2.me/theorems/2399c329-7dff-5cec-8c3a-66afef7b68a4
-- title:
--   Odd: selected Pair Matrix det smul
-- statement:
--   Adjacent-pair determinants are invariant under permutation of their
--   labelled integration variables.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L264-L272
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L264-L272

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

theorem ColomboGeneralK2.Odd.selectedPairMatrix_det_smul {m : Nat} {I R : Type*} [CommRing R]
    (Z : I → Fin (2 * m) → Fin 2 → R) (t : Fin m → I)
    (σ : Equiv.Perm (Fin m)) :
    (selectedPairMatrix Z (List.Vector.ofFn (σ • t))).det =
      (selectedPairMatrix Z (List.Vector.ofFn t)).det := by sorry
