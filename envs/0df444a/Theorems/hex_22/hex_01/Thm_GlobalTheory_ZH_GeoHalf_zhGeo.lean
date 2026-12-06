-- Prove2me | Theorems.hex_22.hex_01.Thm_GlobalTheory_ZH_GeoHalf_zhGeo
-- name    : GlobalTheory.ZH.GeoHalf.zhGeo
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:30:11.038482+00:00
-- url     : https://prove2.me/theorems/2201f96b-ddf3-5867-bedb-de92175790d7
-- title:
--   Geo Half: zh Geo
-- statement:
--   The Geo Half construction uses the zh Geo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SemiAbelianSchemeUniformisationExistsGeometric.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SemiAbelianSchemeUniformisationExistsGeometric.lean#L31-L32

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_20.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_OLinBaseChangeSt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d6.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecOfIso
import Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemHasTestsOfRealPointStatement
import Definitions.hex_a0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSemiAbelianGroupSchemeCubicalBundleClosureStatement
import Definitions.hex_dc.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianLocusEqTrivialTorusLocusProperStatement
import Definitions.hex_d5.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaModelCoordinatesLocalBasisStatement
import Definitions.hex_77.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalNormalDomainStatement
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseFactsHasGeoExistsClos
import Definitions.hex_00.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTwistSections
import Definitions.hex_3c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPullback
import Definitions.hex_b2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionExtendingTorsionPointsSupport
import Definitions.hex_97.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSectionsIndependentOnClosedFibreStatement
import Definitions.hex_d0.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CharEqZeroOfIsProper
import Definitions.hex_33.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyOfFourPropertiesGroupSchemeStatement
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemiAbelianSchemeUniformisationExistsGeometric
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.ZH.GeoHalf.zhGeo : (∀ (T K : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Field K] [Algebra T K] [IsFractionRing T K] (G G' : Over (Sp T)) [GrpObj G] [GrpObj G'], IsSemiAbelian G → IsSemiAbelian G' → ∀ f : (Over.pullback (spMap (algebraMap T K))).obj G ⟶ (Over.pullback (spMap (algebraMap T K))).obj G', IsMonHom f → ∃! F : G ⟶ G', IsMonHom F ∧ (Over.pullback (spMap (algebraMap T K))).map F = f) → GlobalTheory.Published.SemistableReductionSt → ThmUSt → Laws → Laws2 → Laws3 → Laws4 → Laws5 → UTorsSt → ZHGeoSt := by sorry
