-- Prove2me | Theorems.hex_34.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_TwoLevelLat_isDegOn_of_tens_neg_one
-- name    : GlobalTheory.CompanionTheory.Ar.TwoLevelLat.isDegOn_of_tens_neg_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:46:26.093639+00:00
-- url     : https://prove2.me/theorems/340e1ff5-f708-5c5f-8818-45d44c9abd06
-- title:
--   Two Level Lat: is Deg On of tens neg one
-- statement:
--   The Two Level Lat construction uses the is Deg On of tens neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeFlagCmTypeDegree.lean#L159-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeFlagCmTypeDegree.lean#L159-L167

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_83.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualRevDualRev
import Definitions.hex_16.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeFlagCmTypeDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Num.HodgeModel
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TwoLevelLat
noncomputable section
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
variable {K : Type} [Fintype K] {J : K → Type}

theorem GlobalTheory.CompanionTheory.Ar.TwoLevelLat.isDegOn_of_tens_neg_one {Λ Λ' : Lat ξ Ω} {T : Set (Cpt ξ)} (hΛ : ∀ q ∈ T, Λ' q = Λ q)
    {y : (Σ k, J k) → Ω} {a : K → ℤ} {e : Ω}
    (h : (Lat.tens (fun _ : Unit => Λ) fun _ => (-1 : ℤ)).IsDegOn Set.univ y a e) :
    Λ'.IsDegOn T y (-a) e⁻¹ := by sorry
