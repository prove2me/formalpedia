-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.HilbertPairing.norm_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:09:47.094932+00:00
-- url     : https://prove2.me/submissions/caa50eb2-c60d-4e43-baa5-28127511d8d7

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_97.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_ClosureBound
import Theorems.hex_f0.hex_11.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_split
import Theorems.hex_51.hex_f3.Thm_PositivityTheory_KB_SpectralGap_HilbertPairing_inner_P_q

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.HilbertPairing
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (W : Submodule ℝ H) [W.HasOrthogonalProjection]
namespace PositivityTheory.KB.SpectralGap.HilbertPairing
theorem _root_.solution (x : H) : ‖x‖ ^ 2 = ‖W.starProjection x‖ ^ 2 + ‖q W x‖ ^ 2 := by
  conv_lhs => rw [split W x]
  rw [norm_add_sq_real, inner_P_q, mul_zero, add_zero]
end PositivityTheory.KB.SpectralGap.HilbertPairing
