-- Prove2me | Theorems.hex_34.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatFlag_exists_natCast_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LatFlag.exists_natCast_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T01:42:35.611163+00:00
-- url     : https://prove2.me/theorems/3451f091-0ac0-5a78-895e-3ca1b2cafc75
-- title:
--   Lat Flag: exists nat Cast eq
-- statement:
--   The Lat Flag construction uses the exists nat Cast eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DedekindConstantsDegreeTwo.lean#L175-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DedekindConstantsDegreeTwo.lean#L175-L201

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

theorem GlobalTheory.CompanionTheory.Ar.Num.LatFlag.exists_natCast_eq (A : Type) [CommRing A] [IsDomain A] [Module.Finite ℤ A] (m : Ideal A) [m.IsPrime]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra A O] [IsLocalization.AtPrime O m]
    (hinj : Function.Injective (algebraMap A O)) (p : ℕ) (hp : p.Prime) (ϖ : O) (hϖ : Irreducible ϖ) :
    ∃ (n : ℕ) (u : O), IsUnit u ∧ (p : O) = u * ϖ ^ n := by sorry
