-- Prove2me | Theorems.hex_20.hex_cd.Thm_GlobalTheory_AbLocusProperNormal_isProper_restrict_of_subset_abLocus
-- name    : GlobalTheory.AbLocusProperNormal.isProper_restrict_of_subset_abLocus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:35:23.259052+00:00
-- url     : https://prove2.me/theorems/20cd727f-3b8d-5c80-9a7d-f1ed8760a353
-- title:
--   Ab Locus Proper Normal: is Proper restrict of subset ab Locus
-- statement:
--   The Ab Locus Proper Normal construction uses the is Proper restrict of subset ab Locus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProperRestrictOfSubsetAbLocus.lean#L62-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProperRestrictOfSubsetAbLocus.lean#L62-L93

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_a7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperOfProperSpecialFibreUniversallyOpenDvrStatement
import Definitions.hex_e4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperOfCompleteDVRLiftGenericPointStatement
import Definitions.hex_99.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyUniformisationTraitInAbelianLocus
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_82.hex_60.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianLocusIsOpenOfOpenImmersionCover
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_93.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperRestrictOfSubsetAbLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.AbLocusProperNormal

theorem GlobalTheory.AbLocusProperNormal.isProper_restrict_of_subset_abLocus : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] (G : Over (Sp R)) [GrpObj G], IsSemiAbelian G → ∀ W : (Sp R).Opens, (W : Set (Sp R)) ⊆ abLocus G → IsProper (G.hom ∣_ W) := by sorry
