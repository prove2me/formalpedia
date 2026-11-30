-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.HilbertPairing.inner_x_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:23:53.338209+00:00
-- url     : https://prove2.me/submissions/88fb98d8-2a42-4d5d-b690-a3351653b48c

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
theorem _root_.solution (x : H) : ⟪x, W.starProjection x⟫_ℝ = ‖W.starProjection x‖ ^ 2 := by
  have h := split W x
  calc ⟪x, W.starProjection x⟫_ℝ = ⟪W.starProjection x + q W x, W.starProjection x⟫_ℝ := by rw [← h]
    _ = _ := by
      rw [inner_add_left, real_inner_comm (W.starProjection x) (q W x), inner_P_q, add_zero, real_inner_self_eq_norm_sq]
end PositivityTheory.KB.SpectralGap.HilbertPairing
