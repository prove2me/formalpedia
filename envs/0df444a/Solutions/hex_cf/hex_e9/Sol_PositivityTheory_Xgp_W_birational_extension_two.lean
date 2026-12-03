-- Prove2me | solution 1 for PositivityTheory.Xgp.W.birational_extension_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T23:11:11.690721+00:00
-- url     : https://prove2.me/submissions/ec47597d-344e-4456-b279-b5dc6d474412

import Mathlib
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Definitions.hex_21.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEq
import Definitions.hex_74.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackPullback
import Definitions.hex_89.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFnFieldTrdeg
import Definitions.hex_d9.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagFormDiv
import Definitions.hex_43.hex_15.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapInitialVertex
import Theorems.hex_ce.hex_20.Thm_PositivityTheory_Xgp_W_isBlockMap_initial_vertex
import Theorems.hex_9d.hex_e6.Thm_PositivityTheory_Xgp_W_birational_of_regO
import Theorems.hex_d9.hex_41.Thm_PositivityTheory_Xgp_W_regO_of_birational
import Theorems.hex_69.hex_cc.Thm_PositivityTheory_Xgp_W_HasVal_pull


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
open CoordinateConeArithVar
namespace PositivityTheory.Xgp.W
theorem _root_.solution (hb : Birational y) (A : ι k₀ → Φ) : Birational (ext2 y k₀ A) :=
  birational_of_regO fun s => ⟨s, HasVal.pull (isBlockMap_initial_vertex k₀) (RingHom.id Φ) (y' := ext2 y k₀ A)
    (z' := ext2 y k₀ A) rfl (regO_of_birational hb s)⟩
end PositivityTheory.Xgp.W
