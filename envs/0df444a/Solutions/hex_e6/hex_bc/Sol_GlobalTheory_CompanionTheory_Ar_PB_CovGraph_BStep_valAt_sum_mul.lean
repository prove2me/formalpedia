-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.CovGraph.BStep.valAt_sum_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:51:22.440122+00:00
-- url     : https://prove2.me/submissions/10792f69-2867-4e98-a096-7e2ecfe22a0e

import Mathlib
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_c1.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesPullbackStatement
import Definitions.hex_03.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesAtBasePointStatement
import Definitions.hex_0c.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverBasePointMapsToPointsStatement
import Definitions.hex_32.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CoordinateRatioValueAtPointStatement
import Definitions.hex_75.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseFunctionValueAtPointStatement
import Definitions.hex_d5.hex_db.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesLiftPoint
import Theorems.hex_05.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_BStep_isValueAt_sum
import Theorems.hex_00.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_BStep_isValueAt_valAt
import Theorems.hex_b3.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_mul_d91c22cfe178
import Theorems.hex_3f.hex_44.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_valAt_eq_31bc992f98c6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovGraph GlobalTheory.CompanionTheory.Ar.PB.CovGraph.BStep
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {x : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
namespace GlobalTheory.CompanionTheory.Ar.PB.CovGraph.BStep
theorem _root_.solution (hz : z ∈ mcPts (mCoordIdeal x)) {α : Type} (S : Finset α) (f g : α → Ω)
    (hf : ∀ i ∈ S, RegAt x (mCoordIdeal z) (f i)) (hg : ∀ i ∈ S, RegAt x (mCoordIdeal z) (g i)) :
    valAt x (∑ i ∈ S, f i * g i) z = ∑ i ∈ S, valAt x (f i) z * valAt x (g i) z :=
  valAt_eq hz (isValueAt_sum S _ _ fun i hi =>
    isValueAt_mul (isValueAt_valAt hz (hf i hi)) (isValueAt_valAt hz (hg i hi)))
end GlobalTheory.CompanionTheory.Ar.PB.CovGraph.BStep
