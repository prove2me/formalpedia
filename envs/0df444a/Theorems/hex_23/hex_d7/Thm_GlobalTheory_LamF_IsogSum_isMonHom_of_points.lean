-- Prove2me | Theorems.hex_23.hex_d7.Thm_GlobalTheory_LamF_IsogSum_isMonHom_of_points
-- name    : GlobalTheory.LamF.IsogSum.isMonHom_of_points
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:15:27.507524+00:00
-- url     : https://prove2.me/theorems/23d7ae53-d4b5-5808-bbf9-56a7a6e4c27b
-- title:
--   Isog Sum: is Mon Hom of points
-- statement:
--   The Isog Sum construction uses the is Mon Hom of points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsInverseIsogenySumOfCmHoms.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsInverseIsogenySumOfCmHoms.lean#L18-L29

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_78.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsInverseIsogenyRingOfIntegersStatement
import Definitions.hex_3f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsProdPolAVStatement
import Definitions.hex_df.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolarisedAbelianSchemePowerStatement
import Definitions.hex_47.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PointsSumsEqProducts
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsInverseIsogenySumOfCmHoms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
open GlobalTheory GlobalTheory.LamF GlobalTheory.LamF.IsogSum
variable {S : Scheme.{0}}

theorem GlobalTheory.LamF.IsogSum.isMonHom_of_points {G H : Over S} [GrpObj G] [GrpObj H] (f : G ⟶ H)
    (h : ∀ (T : Over S) (a b : T ⟶ G), (a * b) ≫ f = a ≫ f * b ≫ f) : IsMonHom f := by sorry
