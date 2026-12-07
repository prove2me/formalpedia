-- Prove2me | Theorems.hex_19.hex_7f.Thm_ModelDimension_ModelDim_ringKrullDim_eq
-- name    : ModelDimension.ModelDim.ringKrullDim_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:56:06.886527+00:00
-- url     : https://prove2.me/theorems/197f1b2c-3110-507a-93b4-f5a87de9dcb1
-- title:
--   Model Dim: ring Krull Dim eq
-- statement:
--   The Model Dim construction uses the ring Krull Dim eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/KrullDimension/TopologicalKrullDimModel.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/KrullDimension/TopologicalKrullDimModel.lean#L18-L29

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_ee.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimConeImageOfBirationalLinearSystem
import Definitions.hex_e9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegrality
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_32.hex_b0.Def_CompanionTheory_AutomorphicTheory_KrullDimension_TopologicalKrullDimModel
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompHt
open ModelDimension ModelDimension.ModelDim

theorem ModelDimension.ModelDim.ringKrullDim_eq {A Ω : Type} [CommRing A] [Field Ω] [CharZero Ω] (φ : A →+* Ω)
    (hφ : Function.Injective φ) (hfr : ∀ x : Ω, ∃ a b : A, x = φ a / φ b) (hft : Algebra.FiniteType ℤ A) {d : ℕ}
    (hd : Algebra.trdeg ℤ Ω = d) : ringKrullDim A = (d + 1 : ℕ) := by sorry
