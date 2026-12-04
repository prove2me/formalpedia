-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiOneP.dvd_of_normC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:45:43.798178+00:00
-- url     : https://prove2.me/submissions/3db0eeea-0594-45e9-9fe2-d1c02cb03bfc

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Theorems.hex_12.hex_15.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_normC_int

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
variable (D : D7)
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
theorem _root_.solution {k : ℤ} {n : ℕ} (h : ‖(k : ℂ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ))) :
    (p ^ n : ℤ) ∣ k := by
  rw [normC_int] at h
  exact (Padic.norm_int_le_pow_iff_dvd k n).mp h
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
