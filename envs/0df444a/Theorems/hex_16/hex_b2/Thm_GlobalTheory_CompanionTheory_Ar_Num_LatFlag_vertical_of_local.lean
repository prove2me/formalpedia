-- Prove2me | Theorems.hex_16.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_vertical_of_local
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LatFlag.vertical_of_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T01:42:46.237071+00:00
-- url     : https://prove2.me/theorems/16b2b1df-a21a-5d2d-8b6f-91488db5ccd5
-- title:
--   Lat Flag: vertical of local
-- statement:
--   The Lat Flag construction uses the vertical of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DedekindConstantsDegreeTwo.lean#L497-L539
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DedekindConstantsDegreeTwo.lean#L497-L539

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

theorem GlobalTheory.CompanionTheory.Ar.Num.LatFlag.vertical_of_local (K : Type) [Fintype K] [DecidableEq K] (J : K → Type) [∀ k, Fintype (J k)] (Ω : Type)
    [Field Ω] (y : (Σ k, J k) → Ω) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O Ω]
    (ϖ : O) (f g : MvPolynomial (Σ k, J k) O) (bf bg : K → ℕ)
    (hbf : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog f bf) (hbg : GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog g bg)
    (hf : aeval y f ≠ 0) (hg : aeval y g ≠ 0)
    (H : ∀ c : (k : K) → J k, segreVec y c ≠ 0 → ∀ P : Ideal (chartRing O (segreVec y) c), P.IsPrime →
      (∀ s : chartRing O (segreVec y) c, (s : Ω) = algebraMap O Ω ϖ → s ∉ P) →
      ∃ s t : chartRing O (segreVec y) c, s ∉ P ∧ t ∉ P ∧
        (s : Ω) * (aeval y f * ∏ k, y ⟨k, c k⟩ ^ bg k) = (t : Ω) * (aeval y g * ∏ k, y ⟨k, c k⟩ ^ bf k)) :
    GroundTheory.Heights₂.Heights.NumbersDVR.IsVerticalDivisor (pointIdeal O y) ϖ (fun k => (bf k : ℤ) - bg k) f g := by sorry
