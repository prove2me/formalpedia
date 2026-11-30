-- Prove2me | Theorems.hex_23.hex_2b.Thm_ColomboGeneralK2_Odd_disjoint_smul_orderedChamber
-- name    : ColomboGeneralK2.Odd.disjoint_smul_orderedChamber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:35:46.222136+00:00
-- url     : https://prove2.me/theorems/232bb50a-3698-444c-8632-de6c6bfafac6
-- title:
--   Odd: disjoint smul ordered Chamber
-- statement:
--   Distinct coordinate permutations give disjoint strict chambers.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L115-L134
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOrderedChamber.lean#L115-L134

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

theorem ColomboGeneralK2.Odd.disjoint_smul_orderedChamber {m : Nat}
    (σ : Equiv.Perm (Fin m)) (hσ : σ ≠ 1) :
    Disjoint (σ • orderedChamber m) (orderedChamber m) := by sorry
