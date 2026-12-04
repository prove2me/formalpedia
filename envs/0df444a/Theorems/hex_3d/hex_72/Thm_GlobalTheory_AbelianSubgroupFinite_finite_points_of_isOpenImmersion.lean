-- Prove2me | Theorems.hex_3d.hex_72.Thm_GlobalTheory_AbelianSubgroupFinite_finite_points_of_isOpenImmersion
-- name    : GlobalTheory.AbelianSubgroupFinite.finite_points_of_isOpenImmersion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:44:33.786461+00:00
-- url     : https://prove2.me/theorems/3d723592-1353-582f-86cc-e5c7c0a94289
-- title:
--   Abelian Subgroup Finite: finite points of is Open Immersion
-- statement:
--   The Abelian Subgroup Finite construction uses the finite points of is Open Immersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FinitePointsOfIsOpenImmersion.lean#L13-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FinitePointsOfIsOpenImmersion.lean#L13-L46

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_70.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfRangeSubset
import Definitions.hex_8b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePointsAbelianVarietyOfNoTorsionStatement
import Definitions.hex_b6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePointsOfIsOpenImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open TopologicalSpace
open GlobalTheory GlobalTheory.AbelianSubgroupFinite

theorem GlobalTheory.AbelianSubgroupFinite.finite_points_of_isOpenImmersion {k : Type} [Field k] [IsAlgClosed k]
    (N : Over (Sp k)) [GrpObj N] [LocallyOfFiniteType N.hom] [NoetherianSpace N.left]
    {N₀ : Over (Sp k)} (ν : N₀ ⟶ N) [IsOpenImmersion ν.left] (e : 𝟙_ (Over (Sp k)) ⟶ N₀)
    (he : e ≫ ν = η[N]) [Finite (𝟙_ (Over (Sp k)) ⟶ N₀)] : Finite (𝟙_ (Over (Sp k)) ⟶ N) := by sorry
