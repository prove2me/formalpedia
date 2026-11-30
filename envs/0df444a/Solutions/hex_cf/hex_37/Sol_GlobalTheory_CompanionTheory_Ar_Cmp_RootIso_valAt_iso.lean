-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.RootIso.valAt_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:59:49.702422+00:00
-- url     : https://prove2.me/submissions/5e9edffc-a48c-4cdf-a8cb-bd7671847b14

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_21.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DegreeLatticeQuotientFormsStatement
import Definitions.hex_64.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagVectorBundleTransportStatement
import Definitions.hex_be.hex_80.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionNormIsomorphicLinesStatement
import Definitions.hex_ea.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptIsoCompare
import Theorems.hex_31.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_specializes_iso
import Theorems.hex_5b.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_stalkMap_bijective
import Theorems.hex_f7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_genMap_stalk
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
variable {X X' : Scheme.{0}} {Ω : Type} [Field Ω]
variable {R : Type} [CommRing R] [IsLocalRing R]
namespace GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
theorem _root_.solution (e : X' ≅ X) (ξ' : Spec (CommRingCat.of Ω) ⟶ X') (z : Spec (CommRingCat.of R) ⟶ X') (a : Ω) (r : R) :
    ValAt (ξ' ≫ e.hom) (z ≫ e.hom) a r ↔ ValAt ξ' z a r := by
  constructor
  · rintro ⟨h, s, hs, hr⟩
    have h' : genPt ξ' ⤳ centre z := specializes_iso e h
    refine ⟨h', (e.hom.stalkMap (centre z)).hom s, ?_, ?_⟩
    · exact (genMap_stalk ξ' e.hom ⟨centre z, h'⟩ h s).trans hs
    · rw [← hr]
      exact (congrArg (fun t => t.hom s) (Scheme.stalkClosedPointTo_comp z e.hom)).symm
  · rintro ⟨h', s', hs, hr⟩
    obtain ⟨s, rfl⟩ := (stalkMap_bijective e (centre z)).2 s'
    have h : genPt (ξ' ≫ e.hom) ⤳ e.hom (centre z) := h'.map e.hom.continuous
    refine ⟨h, s, ?_, ?_⟩
    · exact (genMap_stalk ξ' e.hom ⟨centre z, h'⟩ h s).symm.trans hs
    · rw [← hr]
      exact congrArg (fun t => t.hom s) (Scheme.stalkClosedPointTo_comp z e.hom)
end GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
