-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.HilbertPairing.q_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:04:11.37237+00:00
-- url     : https://prove2.me/submissions/43a1fcfb-f907-4a3b-87bf-773e2c385364

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_97.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_ClosureBound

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
theorem _root_.solution (x y : H) : ⟪q W x, y⟫_ℝ = ⟪x, q W y⟫_ℝ := by
  simp only [q, inner_sub_left, inner_sub_right, Submodule.inner_starProjection_left_eq_right]
end PositivityTheory.KB.SpectralGap.HilbertPairing
