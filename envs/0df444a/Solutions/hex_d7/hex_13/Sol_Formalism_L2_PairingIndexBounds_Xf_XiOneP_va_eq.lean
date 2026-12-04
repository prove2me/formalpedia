-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiOneP.va_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:16.963568+00:00
-- url     : https://prove2.me/submissions/e7f2c8df-ff0b-4fbb-a172-3d619721b2c3

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Theorems.hex_de.hex_72.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_embV_sum
import Theorems.hex_fb.hex_3d.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_embV_natsmul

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
theorem _root_.solution {r : ℕ} (p n : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E) (a : Fin r → Fin (p ^ n)) :
    vecN D (tor0 D cc δ) δ p n b a = Xv D cc δ b a := by
  unfold vecN Xv ee
  rw [embV_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [embV_natsmul, smul_comm]
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
