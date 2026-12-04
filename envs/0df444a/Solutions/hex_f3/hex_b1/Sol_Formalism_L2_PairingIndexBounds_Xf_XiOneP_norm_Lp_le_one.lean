-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiOneP.norm_Lp_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:20:19.977491+00:00
-- url     : https://prove2.me/submissions/24544751-fcf2-45a0-a955-43dd278439c2

import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_08.hex_5b.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopNorm
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Theorems.hex_2c.hex_6c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_normC_int_le_one
import Theorems.hex_e9.hex_dd.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_norm_max
import Theorems.hex_28.hex_42.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_tr_int
import Theorems.hex_ec.hex_ba.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_nm_int
import Theorems.hex_71.hex_1a.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_Lp_int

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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiOneP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable (D : D7)
variable {p : ℕ} [hp : Fact p.Prime]
variable (D : D7) {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.PairingIndexBounds.Xf.XiOneP
theorem _root_.solution (z : 𝓞 D.host.K) : ‖Lp D lam (oE D z)‖ ≤ 1 := by
  obtain ⟨t, ht⟩ := tr_int D z
  obtain ⟨n, hn⟩ := nm_int D z
  have hrelE : oE D z ^ 2 = (t : D.host.E) * oE D z - n := by rw [← ht, ← hn]; ring
  have hrel : (Lp D lam (oE D z)) ^ 2 = (t : ℂ_[p]) * Lp D lam (oE D z) - n := by
    have := congrArg (Lp D lam) hrelE
    rwa [map_pow, map_sub, map_mul, Lp_int, Lp_int] at this
  set x := Lp D lam (oE D z)
  by_contra hgt
  push Not at hgt
  have h1 : ‖x‖ ^ 2 ≤ max (‖(t : ℂ_[p])‖ * ‖x‖) ‖(n : ℂ_[p])‖ := by
    rw [← norm_pow, hrel, sub_eq_add_neg]
    calc _ ≤ max ‖(t : ℂ_[p]) * x‖ ‖-(n : ℂ_[p])‖ := norm_max _ _
      _ = _ := by rw [norm_mul, norm_neg]
  have ht1 := normC_int_le_one (p := p) t
  have hn1 := normC_int_le_one (p := p) n
  rcases le_max_iff.mp h1 with h | h
  · nlinarith [norm_nonneg x, norm_nonneg (t : ℂ_[p])]
  · nlinarith
end Formalism.L2.PairingIndexBounds.Xf.XiOneP
