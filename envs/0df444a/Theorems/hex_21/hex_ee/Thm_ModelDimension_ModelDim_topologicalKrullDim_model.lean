-- Prove2me | Theorems.hex_21.hex_ee.Thm_ModelDimension_ModelDim_topologicalKrullDim_model
-- name    : ModelDimension.ModelDim.topologicalKrullDim_model
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:56:36.483475+00:00
-- url     : https://prove2.me/theorems/21ee23cd-8567-5ebc-baf1-ee8a102e27a8
-- title:
--   Model Dim: topological Krull Dim model
-- statement:
--   The Model Dim construction uses the topological Krull Dim model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/KrullDimension/TopologicalKrullDimModel.lean#L31-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/KrullDimension/TopologicalKrullDimModel.lean#L31-L58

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

theorem ModelDimension.ModelDim.topologicalKrullDim_model {o Ω : Type} [CommRing o] [Field Ω] [CharZero Ω] [Algebra o Ω]
    (ho : Algebra.FiniteType ℤ o) (M : GlobalTheory.ZH.RatModel o Ω) {d : ℕ} (hd : Algebra.trdeg ℤ Ω = d) :
    topologicalKrullDim M.Z = (d + 1 : ℕ) := by sorry
