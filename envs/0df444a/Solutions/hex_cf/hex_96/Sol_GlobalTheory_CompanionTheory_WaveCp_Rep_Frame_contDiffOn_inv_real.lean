-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCp.Rep.Frame.contDiffOn_inv_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:13:35.373436+00:00
-- url     : https://prove2.me/submissions/2f49fef4-d2d4-4689-ad2f-b789c636aeb4

import Mathlib
import Definitions.hex_86.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeSqrtMulSum
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_da.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnInvReal
import Theorems.hex_16.hex_a7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_contDiffOn_inv_det_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep GlobalTheory.CompanionTheory.WaveCp.Rep.Frame
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveCp.Rep.Frame
theorem _root_.solution : ContDiffOn ℝ ∞ (fun x : Mat n => x⁻¹) (GLs n) :=
  ReciprocityTheory.ChartRestriction.DS.Lap.LemK.contDiffOn_inv_det_ne_zero.restrict_scalars ℝ
end GlobalTheory.CompanionTheory.WaveCp.Rep.Frame
