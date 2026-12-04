-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ctx.phi_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:36:14.551738+00:00
-- url     : https://prove2.me/submissions/34f553c7-c48d-4a6e-9bc6-2b81c639038a

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove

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
namespace Ctx
theorem _root_.solution (X : Ctx D cc δ p lam La₁ La b₁ b c d n ε Φ Np) {a : Fin r → ℤ_[p]}
    (x : Fin r → ℤ_[p]) (hx : ∀ i, zcH (a i) = ∑ j, tKc D lam (c i j) * zcH (x j)) : Φ a = 1 := X.phi1 a ⟨x, hx⟩
end Ctx
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
