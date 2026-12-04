-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Bd.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:57:12.333068+00:00
-- url     : https://prove2.me/submissions/6e49323e-118e-4b13-8f60-c4d75e57881c

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_01.hex_e6.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_pz_mono
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1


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
variable (D : D7) {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
variable {D lam}
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace Bd
theorem _root_.solution {a : D.host.K} {e1 e2 f1 f2 : ℤ} (h : Bd D lam a e1 e2) (h1 : e1 ≤ f1) (h2 : e2 ≤ f2) :
    Bd D lam a f1 f2 := ⟨h.1.trans (pz_mono h1), h.2.trans (pz_mono h2)⟩
end Bd
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
