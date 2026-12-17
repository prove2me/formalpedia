-- Prove2me | Theorems.hex_1e.hex_3f.Thm_GlobalTheory_T_lineBundleFamilyParamInjective_of_geomFiberInjective
-- name    : GlobalTheory.T.lineBundleFamilyParamInjective_of_geomFiberInjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:11:26.327019+00:00
-- url     : https://prove2.me/theorems/1e3f5b2d-6c76-59ed-a247-1f2eb801da60
-- title:
--   T: line Bundle Family Param Injective of geom Fiber Injective
-- statement:
--   The T construction uses the line Bundle Family Param Injective of geom Fiber Injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleFamilyParamInjectiveOfGeomFiberInjectiStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleFamilyParamInjectiveOfGeomFiberInjectiStatement.lean#L12-L13

import Mathlib
import Definitions.hex_a8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleFamilyParamInjectiveOfGeomFiberInjecti
import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c4.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleFamilyParamInjectiveOfGeomFiberInjectiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lineBundleFamilyParamInjective_of_geomFiberInjective : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → ∀ (U : Over (Sp R)) (M : LB (A ⊗ U).left), LocallyOfFiniteType U.hom → Fam A M → FibInj A M → Inj A M := by sorry
