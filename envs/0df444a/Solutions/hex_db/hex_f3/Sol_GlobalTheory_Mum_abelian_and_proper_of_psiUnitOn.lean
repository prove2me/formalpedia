-- Prove2me | solution 1 for GlobalTheory.Mum.abelian_and_proper_of_psiUnitOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T21:57:48.582954+00:00
-- url     : https://prove2.me/submissions/babcc2d2-5341-4f44-b3be-4b2c7afd1ccc

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupAbelianWhereTrivialisationsUnitsStatement
import Definitions.hex_80.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperUniformisedSemiAbelianOverOpenInAbLocusStatement
import Definitions.hex_a1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianProperUniformisedWhereTrivialisationsGene
import Theorems.hex_c5.hex_2b.Thm_GlobalTheory_T_isProper_uniformisedSemiAbelian_over_open_in_abLocus
import Theorems.hex_b2.hex_2e.Thm_GlobalTheory_T_uniformised_group_abelian_where_trivialisations_units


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
open GlobalTheory GlobalTheory.Mum
namespace GlobalTheory.Mum
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ U : Unif (maximalIdeal R) D A G, ∀ W : (Sp R).Opens, (∀ y, PsiUnitOn D.toPre y W) → (W : Set (Sp R)) ⊆ abLocus G ∧ IsProper (G.hom ∣_ W) := by
  intro R _ _ _ hB D A G _ _ hG U W hW
  exact ⟨GlobalTheory.T.uniformised_group_abelian_where_trivialisations_units R hB D A G hG U W hW, GlobalTheory.T.isProper_uniformisedSemiAbelian_over_open_in_abLocus R hB D A G hG U W (GlobalTheory.T.uniformised_group_abelian_where_trivialisations_units R hB D A G hG U W hW)⟩
end GlobalTheory.Mum
