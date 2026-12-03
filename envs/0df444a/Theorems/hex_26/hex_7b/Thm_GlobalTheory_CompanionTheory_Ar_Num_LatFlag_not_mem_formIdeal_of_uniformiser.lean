-- Prove2me | Theorems.hex_26.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_not_mem_formIdeal_of_uniformiser
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LatFlag.not_mem_formIdeal_of_uniformiser
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T01:42:34.201215+00:00
-- url     : https://prove2.me/theorems/267bed96-1cc7-57fd-a31b-2dca1a80d2dc
-- title:
--   Lat Flag: not mem form Ideal of uniformiser
-- statement:
--   The Lat Flag construction uses the not mem form Ideal of uniformiser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DedekindConstantsDegreeTwo.lean#L478-L493
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DedekindConstantsDegreeTwo.lean#L478-L493

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_75.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOneStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_1c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatFlag
open GroundTheory.Heights₂.Heights.NumbersDVR (pointConeMap blockWeight IsRelevant IsVerticalDivisor)
variable {K : Type} [Fintype K] [DecidableEq K] {J : K → Type} {Ω : Type} [Field Ω]
  (y : (Σ k, J k) → Ω)
variable {O : Type} [CommRing O] [Algebra O Ω]

theorem GlobalTheory.CompanionTheory.Ar.Num.LatFlag.not_mem_formIdeal_of_uniformiser {c : (k : K) → J k} (hc : segreVec y c ≠ 0)
    {W : Ideal (MvPolynomial (Σ k, J k) O)} (hW : W.IsPrime) (hPW : pointIdeal O y ≤ W)
    (hxW : ∀ b : K → ℕ, (∏ k, X ⟨k, c k⟩ ^ b k : MvPolynomial (Σ k, J k) O) ∉ W) {ϖ : O}
    (hϖW : (C ϖ : MvPolynomial (Σ k, J k) O) ∉ W) (s : chartRing O (segreVec y) c)
    (hs : (s : Ω) = algebraMap O Ω ϖ) : s ∉ formIdeal y c hc W := by sorry
