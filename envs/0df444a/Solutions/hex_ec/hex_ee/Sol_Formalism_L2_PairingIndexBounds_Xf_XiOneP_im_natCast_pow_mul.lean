-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiOneP.im_natCast_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:49:06.565159+00:00
-- url     : https://prove2.me/submissions/33ac544f-39f8-4d67-b92f-462157c3bc8a

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiOneP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
theorem _root_.solution (p n : ℕ) (w : ℂ) : ((p : ℂ) ^ n * w).im = (p : ℝ) ^ n * w.im := by
  have : (p : ℂ) ^ n = (((p : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.im_ofReal_mul]
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
