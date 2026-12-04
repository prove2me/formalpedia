-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.Ctx.exY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:54:00.854343+00:00
-- url     : https://prove2.me/submissions/e2488591-2952-4ecf-8f3e-43d4507349a0

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_92.hex_15.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_rat_of_inv
import Theorems.hex_19.hex_e1.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Ctx_exX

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
theorem _root_.solution (X : Ctx D cc δ p lam La₁ La b₁ b c d n ε Φ Np) :
    ∃ Y : Fin r → Fin r → ℤ_[p], ∀ i j, tKc D lam (c i j) = zcH (Y i j) := by
  obtain ⟨Xm, hX⟩ := X.exX
  exact rat_of_inv (fun i j => tKc D lam (c i j)) Xm n hX X.cb
end Ctx
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
