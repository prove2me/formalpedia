-- Prove2me | solution 1 for P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_add_le__5b9eb0b7d81f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:32:23.014275+00:00
-- url     : https://prove2.me/submissions/e29c8747-057f-4bbd-9a1d-daec4f8b5e81

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_e9.hex_dd.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_norm_max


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
variable (D : D7)
variable {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution {x y : ℂ_[p]} {C : ℝ} (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C) : ‖x + y‖ ≤ C :=
  (norm_max _ _).trans (max_le hx hy)
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
