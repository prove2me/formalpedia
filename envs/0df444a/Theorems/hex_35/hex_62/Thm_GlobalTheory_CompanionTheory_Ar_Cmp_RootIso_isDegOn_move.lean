-- Prove2me | Theorems.hex_35.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_isDegOn_move
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.RootIso.isDegOn_move
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:45:24.564675+00:00
-- url     : https://prove2.me/theorems/35623e36-8508-5c64-a707-e45199ff8731
-- title:
--   Root Iso: is Deg On move
-- statement:
--   The Root Iso construction uses the is Deg On move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptIsoCompare.lean#L217-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptIsoCompare.lean#L217-L263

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
variable {X X' : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {ξ' : Spec (CommRingCat.of Ω) ⟶ X'}

theorem GlobalTheory.CompanionTheory.Ar.Cmp.RootIso.isDegOn_move (e : X' ≅ X) (hξ : ξ' ≫ e.hom = ξ) {Λ : Lat ξ Ω} {Λ' : Lat ξ' Ω} {μ : Ω} (hμ : μ ≠ 0)
    (hgen : ∀ q, ∃ t, Λ'.IsGenAt q t)
    (hmem : ∀ (q : Cpt ξ') (h : genPt ξ ⤳ e.hom q.1) (x : Ω), x ∈ Λ' q ↔ μ * x ∈ Λ ⟨e.hom q.1, h⟩) (n : ℤ)
    {K : Type} [Fintype K] {ι : K → Type} {y : (Σ k, ι k) → Ω} {a : K → ℤ} {c₀ : Ω}
    (hD : (Lat.tens (fun _ : Unit => Λ') fun _ => n).IsDegOn Set.univ y a c₀) :
    (Lat.tens (fun _ : Unit => Λ) fun _ => n).IsDegOn Set.univ y a (μ ^ n * c₀) := by sorry
