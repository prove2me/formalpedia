-- Prove2me | Theorems.hex_3a.hex_a1.Thm_GlobalTheory_AbelianSubgroupFinite_isCommMonObj_of_mono
-- name    : GlobalTheory.AbelianSubgroupFinite.isCommMonObj_of_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:42:33.167446+00:00
-- url     : https://prove2.me/theorems/3aa101c3-b14e-4f8f-b9c9-74eb3d4a5232
-- title:
--   Abelian Subgroup Finite: is Comm Mon Obj of mono
-- statement:
--   The Abelian Subgroup Finite construction uses the is Comm Mon Obj of mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsLiftOfRangeSubset.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsLiftOfRangeSubset.lean#L21-L26

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_06.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenConnectedComponentOfNoetherianSpace
import Definitions.hex_70.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfRangeSubset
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
open GlobalTheory GlobalTheory.AbelianSubgroupFinite

theorem GlobalTheory.AbelianSubgroupFinite.isCommMonObj_of_mono {𝒞 : Type*} [Category 𝒞] [CartesianMonoidalCategory 𝒞]
    [BraidedCategory 𝒞] {N B : 𝒞} [MonObj N] [MonObj B] [IsCommMonObj B] (ν : N ⟶ B) [Mono ν]
    [IsMonHom ν] : IsCommMonObj N := by sorry
