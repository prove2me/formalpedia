-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcConcT.om_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:45:35.913901+00:00
-- url     : https://prove2.me/submissions/0607f9d7-9743-4b08-b428-191ca92a37ca

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureOperatorFacts
import Definitions.hex_b0.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBound
import Theorems.hex_7f.hex_d7.Thm_GlobalTheory_CompanionTheory_FcConcT_rd_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcConcT
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.FcCls
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
omit [MeasurableSpace (G n)] [BorelSpace (G n)]
namespace GlobalTheory.CompanionTheory.FcConcT
theorem _root_.solution (hOm : OmFormula) {f f' : Mat n → V} (hc : ContDiffOn ℝ ∞ f (GLs n))
    (hc' : ContDiffOn ℝ ∞ f' (GLs n)) (h : ∀ g ∈ GLs n, f g = f' g) :
    ∀ g ∈ GLs n, Om f g = Om f' g := by
  intro g hg
  rw [hOm n V f hc g hg, hOm n V f' hc' g hg]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  rw [rd_congr (rd_congr h _) _ g hg, rd_congr (rd_congr h _) _ g hg]
end GlobalTheory.CompanionTheory.FcConcT
