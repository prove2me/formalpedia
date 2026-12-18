-- Prove2me | Theorems.hex_17.hex_8d.Thm_GlobalTheory_T_openChart_of_smoothFamily_geomFibreInjective
-- name    : GlobalTheory.T.openChart_of_smoothFamily_geomFibreInjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:19:15.220846+00:00
-- url     : https://prove2.me/theorems/178d86b7-5001-5725-9012-aac8dbe9ffd6
-- title:
--   T: open Chart of smooth Family geom Fibre Injective
-- statement:
--   The T construction uses the open Chart of smooth Family geom Fibre Injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OpenChartOfSmoothFamilyGeomFibreInjectiveStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OpenChartOfSmoothFamilyGeomFibreInjectiveStatement.lean#L10-L11

import Mathlib
import Definitions.hex_71.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenChartOfSmoothFamilyGeomFibreInjective
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_ab.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenChartOfSmoothFamilyGeomFibreInjectiveStatement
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

theorem GlobalTheory.T.openChart_of_smoothFamily_geomFibreInjective : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ (U : Over (Sp R)) (M : LB (A ⊗ U).left), SmoothOfRelativeDimension g U.hom → Fam A M → FibInj A M → IsChart A M := by sorry
