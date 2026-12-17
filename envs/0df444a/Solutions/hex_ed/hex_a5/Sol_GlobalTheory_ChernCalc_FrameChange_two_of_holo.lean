-- Prove2me | solution 1 for GlobalTheory.ChernCalc.FrameChange.two_of_holo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:24:00.224494+00:00
-- url     : https://prove2.me/submissions/e290d350-6c71-4162-9fc2-30c854fe74ac

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_83.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MdbarZeroOfHolo
import Theorems.hex_94.hex_c3.Thm_GlobalTheory_SCV_analyticAt_iff_eventually_differentiableAt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open Filter Topology Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.HermFrame
open scoped Matrix ContDiff
open GlobalTheory GlobalTheory.ChernCalc GlobalTheory.ChernCalc.FrameChange
variable {n : ℕ} {r : Type} [Fintype r] {T : V n → Matrix r r ℂ} {v : V n}
omit [Fintype r]
namespace GlobalTheory.ChernCalc.FrameChange
theorem _root_.solution (h : ∀ a b, ∀ᶠ x in 𝓝 v, DifferentiableAt ℂ (fun u => T u a b) x) : MContDiffAt 2 T v :=
  fun a b => ((SCV.analyticAt_iff_eventually_differentiableAt.2 (h a b)).contDiffAt).restrict_scalars ℝ
end GlobalTheory.ChernCalc.FrameChange
