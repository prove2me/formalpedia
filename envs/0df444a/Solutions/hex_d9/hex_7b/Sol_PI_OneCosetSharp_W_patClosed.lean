-- Prove2me | solution 1 for PI.OneCosetSharp.W.patClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:30:27.747388+00:00
-- url     : https://prove2.me/submissions/8fd17134-ee69-415e-9174-a0d31a803b76

import Definitions.hex_57.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_projection2_KappaZero
import Definitions.hex_72.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_projection2_AllowColLt
import Theorems.hex_60.hex_0f.Thm_PI_OneCosetSharp_W_P2_alg_mul
import Theorems.hex_c3.hex_fa.Thm_PI_OneCosetSharp_W_P2_alg_inv
import Theorems.hex_d3.hex_d1.Thm_PI_OneCosetSharp_W_P2_alg_diag
import Theorems.hex_6d.hex_0c.Thm_PI_OneCosetSharp_W_P2_Pm_mul
import Theorems.hex_c1.hex_02.Thm_PI_OneCosetSharp_W_P2_Pm_one
import Theorems.hex_96.hex_24.Thm_PI_OneCosetSharp_W_P2_injs_iff
import Theorems.hex_40.hex_e2.Thm_PI_OneCosetSharp_W_P2_nums_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI.OneCosetSharp PI.OneCosetSharp.Loc PI.OneCosetSharp.LocE
noncomputable section
open PI PI.OneCosetSharp PI.OneCosetSharp.W
open P2
namespace PI.OneCosetSharp.W
theorem _root_.solution : PatClosed := by
  intro k _ k₀ m t j n' c n hN κ₁ κ₂ h₁ h₂
  obtain ⟨hk, hr⟩ := nums_le hN
  rw [injs_iff hk hr] at h₁ h₂
  refine ⟨?_, ?_⟩
  · rw [injs_iff hk hr, Pm_mul]
    refine ⟨alg_mul h₁.1 h₂.1, fun p hp => ?_⟩
    rw [alg_diag h₁.1 h₂.1 p hp, h₁.2 p hp, h₂.2 p hp, mul_one]
  · have hBA : Pm k₀ hk κ₁⁻¹ * Pm k₀ hk κ₁ = 1 := by rw [← Pm_mul, inv_mul_cancel, Pm_one]
    have hB := alg_inv h₁.1 hBA
    rw [injs_iff hk hr]
    refine ⟨hB, fun p hp => ?_⟩
    have := congrFun (congrFun hBA p) p
    rw [alg_diag hB h₁.1 p hp, h₁.2 p hp, mul_one, Matrix.one_apply_eq] at this
    exact this
end PI.OneCosetSharp.W
