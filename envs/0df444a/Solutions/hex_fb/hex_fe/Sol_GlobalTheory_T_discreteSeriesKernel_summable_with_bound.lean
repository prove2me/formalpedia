-- Prove2me | solution 1 for GlobalTheory.T.discreteSeriesKernel_summable_with_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:06:27.478134+00:00
-- url     : https://prove2.me/submissions/985b13f9-a6f5-4763-80a2-52b703eff44c

import Mathlib
import Definitions.hex_0e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesKernelSummableWithBound
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ee.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesKernelSummableWithBoundStatement
import Theorems.hex_2f.hex_7b.Thm_GlobalTheory_Dec_kernel_abs_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : RowsAut) (d : InfinitePlace B.I.F → ℝ) (h : ℝ), IsDSData B d → 1 ≤ B.I.n → LocDec B h → HBig B 32 h → ∀ x y : B.I.GA, Summable (fun γ : B.I.GFset => ‖phe B d (x⁻¹ * γ.1 * y)‖) ∧ ∑' γ : B.I.GFset, ‖phe B d (x⁻¹ * γ.1 * y)‖ ≤ kerC B d * (tau1 B.I x * tau1 B.I y)⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f) := by
  first | exact @GlobalTheory.Dec.kernel_abs_bound | exact GlobalTheory.Dec.kernel_abs_bound | (intros; apply GlobalTheory.Dec.kernel_abs_bound <;> assumption)
end _root_.GlobalTheory.T
