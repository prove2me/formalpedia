-- Prove2me | Theorems.hex_3e.hex_4b.Thm_GlobalTheory_Mum_InvTheta_exists_nonzero
-- name    : GlobalTheory.Mum.InvTheta.exists_nonzero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:12:07.265708+00:00
-- url     : https://prove2.me/theorems/3e4b02b4-c2f9-55d3-800a-3cde71f97bb1
-- title:
--   Inv Theta: exists nonzero
-- statement:
--   The Inv Theta construction uses the exists nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCarriedSectionNonzeroClosedFibre.lean#L159-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCarriedSectionNonzeroClosedFibre.lean#L159-L222

import Mathlib
import Definitions.hex_44.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarried
import Definitions.hex_81.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppEqZeroOfSval
import Definitions.hex_59.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionNonzeroOfExpansionModMaximalIdeal
import Definitions.hex_3a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExpandsAtOfAdmissibleBase
import Definitions.hex_df.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionUniformisationOfTraitUnif
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_71.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsThetaOfNonunit
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_13.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaArc
import Definitions.hex_13.hex_47.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsoUniqueOfRig
import Definitions.hex_91.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedSectionNonzeroClosedFibre
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint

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
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.InvTheta
open GlobalTheory.FamFieldPull

theorem GlobalTheory.Mum.InvTheta.exists_nonzero {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {R' : Type} [CommRing R'] [IsDomain R']
    [IsLocalRing R'] {ρ : R →+* R'} [IsLocalHom ρ] {D : DegData R (maximalIdeal R)} {D' : DegData R' (maximalIdeal R')}
    (hD : IsPullDeg ρ D.toPre D'.toPre) {A' : PolAV (Sp (FractionRing R'))} {G' : Over (Sp R')} [GrpObj G']
    [IsCommMonObj G'] (U' : UnifPre (maximalIdeal R') D' A' G') {f : ∀ α, D.toPre.SecB 1 α}
    {f' : ∀ α, D'.toPre.SecB 1 α}
    (hf : ∀ x, IsSecPull hD.w (D'.toPre.famφB x) (D.toPre.famφB (hD.xe x)) (DegPre.famε 1) (prA hD) (f' x) (f (hD.xe x)))
    (hvan : ∀ α, α ≠ 0 → ∀ j, ((D.toPre.prBe (maximalIdeal R) 0).left.app _).hom ((f α).f j) = 0)
    {x : D.toPre.P.A.left} (hx : D.toPre.P.A.hom x = closedPoint R) (hn : x ∈ nonzeroLocus (f 0))
    {σ : H0 U'.LG.L 1} (hσ : U'.ExpandsAt 0 1 σ f') :
    ∃ g' : G'.left, G'.hom g' = closedPoint R' ∧ g' ∈ secNz (DVR.secOfH0 σ) := by sorry
