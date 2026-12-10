-- Prove2me | Theorems.hex_14.hex_c8.Thm_GlobalTheory_DivStart_exists_locus_over_dense_open
-- name    : GlobalTheory.DivStart.exists_locus_over_dense_open
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T08:59:11.61841+00:00
-- url     : https://prove2.me/theorems/14c8e1df-df0b-5dfc-b06a-48a41f6bde1b
-- title:
--   Div Start: exists locus over dense open
-- statement:
--   The Div Start construction uses the exists locus over dense open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartierLocusOverDenseOpenBase.lean#L20-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartierLocusOverDenseOpenBase.lean#L20-L42

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_dd.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EffCartierComapOfLocal
import Definitions.hex_42.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularRingLocalizationOfComapEqBot
import Definitions.hex_5c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingLocusPullbackAndVanishIntoLocus
import Definitions.hex_e4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffinePreimageLe
import Definitions.hex_90.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartierLocusOverDenseOpenBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.EndOnTorsion
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.DivStart

theorem GlobalTheory.DivStart.exists_locus_over_dense_open : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsDomain R] [IsIntegrallyClosed R] (A : Over (Sp R)) [GrpObj A], IsAbelianScheme A → ∀ V : A.left.Opens, IsAffineOpen V → (∀ s : Sp R, ∃ x ∈ V, A.hom x = s) → ∃ (U : (Sp R).Opens) (c : Pic (A.hom ⁻¹ᵁ U ⊔ V).toScheme), (U : Set (Sp R)).Nonempty ∧ IsLocus c ((A.hom ⁻¹ᵁ U ⊔ V).ι ⁻¹ᵁ V) := by sorry
