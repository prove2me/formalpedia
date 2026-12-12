-- Prove2me | Theorems.hex_30.hex_70.Thm_GlobalTheory_UMin_PrimCmp_mem_of_isIntegralElem
-- name    : GlobalTheory.UMin.PrimCmp.mem_of_isIntegralElem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:22:37.714268+00:00
-- url     : https://prove2.me/theorems/3070c81a-9d4a-5c63-b9ff-4b7d6beba383
-- title:
--   Prim Cmp: mem of is Integral Elem
-- statement:
--   The Prim Cmp construction uses the mem of is Integral Elem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveFamiliesThetaSymmetricMinMemberCompare.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveFamiliesThetaSymmetricMinMemberCompare.lean#L47-L54

import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_a7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingElementarySymmetricUnit
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFamiliesThetaSymmetricMinMemberCompare
import Theorems.hex_8e.hex_8e.Thm_GlobalTheory_Ex_mem_of_isIntegralElem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UMin GlobalTheory.UMin.PrimCmp

theorem GlobalTheory.UMin.PrimCmp.mem_of_isIntegralElem {V K : Type} [CommRing V] [Field K] (i : V →+* K) (W : ValuationSubring K)
    (hW : ∀ v, i v ∈ W) {x : K} (hx : i.IsIntegralElem x) : x ∈ W := by sorry
