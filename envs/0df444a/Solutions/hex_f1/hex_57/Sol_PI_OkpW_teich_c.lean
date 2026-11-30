-- Prove2me | solution 1 for PI.OkpW.teich_c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:55:24.267637+00:00
-- url     : https://prove2.me/submissions/f75c1f98-74df-4461-b58e-a978a716dfe3

import Mathlib
import Definitions.hex_f5.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_CFrob
import Definitions.hex_37.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertPrimeTeichmuller_DvdPowQSub
import Theorems.hex_ab.hex_5e.Thm_PI_OkpW_pinv_lt_one
import Theorems.hex_34.hex_a5.Thm_PI_OkpW_pinv_nonneg
import Theorems.hex_09.hex_58.Thm_PI_OkpW_tau_pow
import Theorems.hex_b9.hex_a5.Thm_PI_OkpW_tau_sub
import Theorems.hex_82.hex_7d.Thm_PI_OkpW_dvd_pow_q_sub
import Theorems.hex_e5.hex_67.Thm_PI_OkpW_teich_spec
import Theorems.hex_be.hex_30.Thm_PI_OkpW_norm_tau_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Filter Topology
noncomputable section
open PI PI.OkpW
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]
namespace PI.OkpW
theorem _root_.solution (τ : K →+* ℂ_[p]) (hq : ∀ b : 𝓞 K, (p : 𝓞 K) ∣ b ^ (p ^ 2) - b) (a b : 𝓞 K)
    (hb : (p : 𝓞 K) ∣ b - a ^ p) : teich τ b = teich τ a ^ p := by
  have h1 := ((teich_spec τ hq a).1).pow p
  have hd : Tendsto (fun k => tseq τ b k - tseq τ a k ^ p) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => (p : ℝ)⁻¹ ^ k) (fun k => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one pinv_nonneg pinv_lt_one)
    have h2 := dvd_pow_q_sub b (a ^ p) hb k
    have h3 := norm_tau_dvd τ h2
    have e : tseq τ b k - tseq τ a k ^ p = τ ((b ^ ((p ^ 2) ^ k) - (a ^ p) ^ ((p ^ 2) ^ k) : 𝓞 K) : K) := by
      simp only [tseq]
      have e2 : (a ^ ((p ^ 2) ^ k)) ^ p = (a ^ p) ^ ((p ^ 2) ^ k) := pow_right_comm _ _ _
      rw [tau_sub, ← tau_pow, e2]
    rw [e]
    exact h3.trans (pow_le_pow_of_le_one pinv_nonneg pinv_lt_one.le (by omega))
  have h4 := h1.add hd
  simp only [add_sub_cancel, add_zero] at h4
  exact tendsto_nhds_unique (teich_spec τ hq b).1 h4
end PI.OkpW
