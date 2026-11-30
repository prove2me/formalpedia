-- Prove2me | Theorems.hex_26.hex_75.Thm_GlobalTheory_PointAlg_onto_of_onto
-- name    : GlobalTheory.PointAlg.onto_of_onto
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:17:43.262624+00:00
-- url     : https://prove2.me/theorems/26752422-f26c-5401-8b67-e125aad9543f
-- title:
--   Point Alg: onto of onto
-- statement:
--   The Point Alg construction uses the onto of onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsNumberFieldPointOfCmPeriodLattice.lean#L79-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsNumberFieldPointOfCmPeriodLattice.lean#L79-L101

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_16.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CountablePointsOfOnto
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_c5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPureVectorsPeriodsSpan
import Definitions.hex_d1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AbelianSchemeSurjectiveOfOntoComplexPoints
import Definitions.hex_20.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldPointOfCountable
import Definitions.hex_f1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldPointOfCmPeriodLattice
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.PointAlg

theorem GlobalTheory.PointAlg.onto_of_onto {R : Type} [CommRing R] [IsDomain R] (σ : R →+* ℂ) (hσ : Function.Injective σ)
    {A B : Over (Sp R)} [GrpObj A] [GrpObj B] (hA : IsAbelianScheme A) (hB : IsAbelianScheme B) {n : ℕ}
    (w : Fin n → (B ⟶ A))
    (h : ∀ y : Over.mk (spMap σ) ⟶ A, ∃ x : Fin n → (Over.mk (spMap σ) ⟶ B), y = (List.ofFn fun i => x i ≫ w i).prod)
    (t : Sp ℂ ⟶ Sp R) (y : Over.mk t ⟶ A) :
    ∃ x : Fin n → (Over.mk t ⟶ B), y = (List.ofFn fun i => x i ≫ w i).prod := by sorry
