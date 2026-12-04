-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.appr_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:51:32.484475+00:00
-- url     : https://prove2.me/submissions/701bb542-cd68-405a-ad13-3cb0c4cde13f

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_17.hex_d3.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_zcH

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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution (x : ℤ_[p]) (n : ℕ) : ‖zcH x - ((x.appr n : ℕ) : ℂ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow (x - ((x.appr n : ℕ) : ℤ_[p])) n).mpr (PadicInt.appr_spec n x)
  rw [← norm_zcH, map_sub, map_natCast] at h
  exact h
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
