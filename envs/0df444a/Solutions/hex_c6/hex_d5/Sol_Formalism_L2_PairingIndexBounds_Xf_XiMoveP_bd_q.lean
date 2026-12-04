-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.bd_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:03:51.296953+00:00
-- url     : https://prove2.me/submissions/fe787a85-3fd0-4340-9014-6256507b67b8

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_ff.hex_2e.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_mono
import Theorems.hex_36.hex_34.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_mul
import Theorems.hex_53.hex_d0.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_ppow_inv
import Theorems.hex_86.hex_59.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_Bd_idem
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono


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
theorem _root_.solution (hId : IsIdem D lam (2 * n + 2) ε) :
    Bd D lam ((ε : D.host.K) * ((p : D.host.K) ^ n)⁻¹) n (-((n : ℤ) + 2)) :=
  ((Bd.idem (by omega) hId).mul (Bd.ppow_inv n)).mono (by omega) (by push_cast; omega)
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
