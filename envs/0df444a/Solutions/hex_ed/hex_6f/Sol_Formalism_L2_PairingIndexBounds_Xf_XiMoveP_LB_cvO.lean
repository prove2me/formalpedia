-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.LB.cvO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:39:14.918225+00:00
-- url     : https://prove2.me/submissions/440d8036-158f-4332-a329-8abcd051f4e0

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
variable {D : D7} {N N' : ℕ} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {La' : AddSubgroup (VC D N N')} {r : ℕ}
  {b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace LB
theorem _root_.solution (h : LB D cc δ p La' b) (u : Fin r → 𝓞 D.host.K) :
    cv D cc δ b (fun i => (u i : D.host.K)) ∈ La' :=
  sum_mem fun i _ => h.ok (u i) _ (h.mem i)
end LB
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
