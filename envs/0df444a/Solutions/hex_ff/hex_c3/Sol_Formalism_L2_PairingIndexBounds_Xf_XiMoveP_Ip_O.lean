-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ip_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:45:09.181795+00:00
-- url     : https://prove2.me/submissions/74f8a276-b16f-4dda-96f6-c01838cd68e0

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_20.hex_f4.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_tKc_apply
import Theorems.hex_8f.hex_87.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_conj_O
import Theorems.hex_f3.hex_b1.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_norm_Lp_le_one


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
theorem _root_.solution (u : 𝓞 D.host.K) : Ip D lam (u : D.host.K) := by
  obtain ⟨u', hu'⟩ := conj_O D u
  refine ⟨norm_Lp_le_one D lam u, ?_⟩
  rw [tKc_apply]
  have := norm_Lp_le_one D lam u'
  rwa [hu'] at this
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
