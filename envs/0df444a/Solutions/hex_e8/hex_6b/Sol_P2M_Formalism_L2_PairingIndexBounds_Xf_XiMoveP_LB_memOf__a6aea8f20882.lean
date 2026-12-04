-- Prove2me | solution 1 for P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_memOf__a6aea8f20882
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:18:05.446752+00:00
-- url     : https://prove2.me/submissions/3ab36175-fd36-41c2-85ce-6a12d17ad90e

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_b8.hex_7c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_LB_memOf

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
variable {N N' : ℕ}
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {p : ℕ} [hp : Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
  {La₁ La : AddSubgroup (VC D N N')} {r : ℕ} {b₁ b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
  {c d : Fin r → Fin r → D.host.K} {n : ℕ} {ε : 𝓞 D.host.K} {Φ : LocallyConstant (Fin r → ℤ_[p]) ℂ} {Np : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
namespace LB
theorem _root_.solution (h : LB D cc δ p La b) (lam : Qbar →+* ℂ_[p]) {ξ : Fin r → D.host.K}
    (hξ : ∀ i, Ip D lam (ξ i)) (hN : PT p La (cv D cc δ b ξ)) : cv D cc δ b ξ ∈ La := by
  obtain ⟨k, hk⟩ := hN
  exact h.memOf lam hξ hk
end LB
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
