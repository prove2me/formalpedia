-- Prove2me | Theorems.hex_3d.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Num_lineVert_chart_pair
-- name    : GlobalTheory.CompanionTheory.Ar.Num.lineVert_chart_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:03:53.575734+00:00
-- url     : https://prove2.me/theorems/3d1e4552-ff21-5275-a9b5-912d9e7e80d9
-- title:
--   Num: line Vert chart pair
-- statement:
--   The Num construction uses the line Vert chart pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/DegreeLatticePrimeScaling.lean#L118-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/DegreeLatticePrimeScaling.lean#L118-L208

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_3e.hex_a5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsCompactUnitaryPointsAtPlaceFstMemCompact
import Definitions.hex_79.hex_77.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DegreeLatticePrimeScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
noncomputable section
variable {K : Type} [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.Num.lineVert_chart_pair [Fintype K] (y : (Σ k, ι k) → Ω) (m : ℕ) (b b' : K → ℤ) (s : Ω)
    (hs : s ≠ 0) (c : ∀ k, ι k) (hc : segreVec y c ≠ 0)
    (h1 : ∀ t ∈ degLat ℤ y b c, ∃ n : ℕ, ∃ t' ∈ degLat ℤ y b' c, (m : Ω) ^ n * t = s * t')
    (h2 : ∀ t' ∈ degLat ℤ y b' c, ∃ n : ℕ, ∃ t ∈ degLat ℤ y b c, (m : Ω) ^ n * (s * t') = t) :
    ∃ (U V : MRing ι ℤ) (dU dV : K → ℕ), IsMultiHomog U dU ∧ IsMultiHomog V dV ∧
      (∀ k, (dV k : ℤ) - dU k = b k - b' k) ∧ s * aeval y U = aeval y V ∧
      ∀ W : Ideal (MRing ι ℤ), W.IsPrime → pointIdeal ℤ y ≤ W → (∀ k, (X ⟨k, c k⟩ : MRing ι ℤ) ∉ W) →
        (C (m : ℤ) : MRing ι ℤ) ∉ W → U ∉ W ∧ V ∉ W := by sorry
