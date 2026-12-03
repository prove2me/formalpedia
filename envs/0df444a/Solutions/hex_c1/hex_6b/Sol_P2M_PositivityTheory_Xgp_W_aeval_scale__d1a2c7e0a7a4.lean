-- Prove2me | solution 1 for P2M_PositivityTheory_Xgp_W_aeval_scale__d1a2c7e0a7a4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T23:00:41.640967+00:00
-- url     : https://prove2.me/submissions/a900159f-2ca5-4f61-a080-87bf38f50ced

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_21.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEq
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_89.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFnFieldTrdeg
import Definitions.hex_d9.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagFormDiv
import Definitions.hex_43.hex_15.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
import Theorems.hex_29.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalFormDivisor_aeval_scale_d6b95e793f4c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
attribute [local instance 2000] PositivityTheory.Xgp.W.intAlg2
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph.GenIdeal GlobalTheory.CompanionTheory.Ar.PB.WSq
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
variable (y : (Σ k, ι k) → Φ) (k₀ : K) (A B : ι k₀ → Φ)
variable {y k₀ B}
namespace PositivityTheory.Xgp.W
theorem _root_.solution {R : Type} [Field R] (u : K → R) (w : (Σ k, ι k) → R) {s : MRing ι} {d : K → ℕ}
    (hs : IsMultiHomog s d) : aeval (fun p => u p.1 * w p) s = (∏ k, u k ^ d k) * aeval w s :=
  GroundTheory.Heights₂.Heights.Inter.DiagonalFormDivisor.aeval_scale u w s d hs
end PositivityTheory.Xgp.W
