-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.norm_sq_mixedToEuclidean_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:25:50.42722+00:00
-- url     : https://prove2.me/submissions/7d4dad5c-e56c-493d-9e4d-b5acc4030cef

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_eb.hex_e4.Def_GroundTheory_GlobalFields_TateThesis_TraceDualLattice
import Definitions.hex_75.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FinrankMulDiscrRpowLeSumSqOfMemTraceDual
import Definitions.hex_76.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsIndependentLeOfDualMin
import Definitions.hex_74.hex_41.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CmFieldSmallIntegralBasis
import Theorems.hex_81.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_sum_norm_sq_embeddings
import Theorems.hex_28.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_norm_sq_mixedToEuclidean

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open NumberField.InfinitePlace NumberField.mixedEmbedding Module GroundTheory.Global
open scoped ComplexConjugate nonZeroDivisors Classical
variable (K : Type) [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution (x : K) :
    ‖mixedToEuclidean K (mixedEmbedding K x)‖ ^ 2 = ∑ σ : K →+* ℂ, ‖σ x‖ ^ 2 := by
  rw [norm_sq_mixedToEuclidean, sum_norm_sq_embeddings]
end GlobalTheory.CompanionTheory.Ar.Cusp
