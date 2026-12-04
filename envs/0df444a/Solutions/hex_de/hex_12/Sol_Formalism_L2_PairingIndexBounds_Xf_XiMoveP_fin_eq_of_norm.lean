-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.fin_eq_of_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:41:43.755875+00:00
-- url     : https://prove2.me/submissions/e4101921-cf03-4b41-bef0-d79679b9032d

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_f1.hex_3a.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_dvd_of_normC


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
theorem _root_.solution {u v : Fin (p ^ n)} (h : ‖((u : ℕ) : ℂ_[p]) - ((v : ℕ) : ℂ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ))) :
    u = v := by
  have h1 : ((p ^ n : ℤ)) ∣ ((u : ℕ) : ℤ) - ((v : ℕ) : ℤ) := by
    apply dvd_of_normC (p := p)
    push_cast
    exact h
  have hu := u.isLt
  have hv := v.isLt
  have h2 : |((u : ℕ) : ℤ) - ((v : ℕ) : ℤ)| < (p ^ n : ℤ) := by
    rw [abs_lt]
    have hu' : ((u : ℕ) : ℤ) < (p ^ n : ℤ) := by exact_mod_cast hu
    have hv' : ((v : ℕ) : ℤ) < (p ^ n : ℤ) := by exact_mod_cast hv
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd h1 h2
  exact Fin.ext (by omega)
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
