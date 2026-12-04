-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.exists_le_iterate_rootRadius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:21:04.119478+00:00
-- url     : https://prove2.me/submissions/fd81dce4-6562-47c7-86af-e13586984656

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Theorems.hex_54.hex_f4.Thm_GroundTheory_PAdicHodge_WABridge_coe_iterate_rootRadius
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution (τ ρ : Set.Ioo (0 : ℝ) 1) :
    ∃ n : ℕ, (ρ : ℝ) ≤ (((frob ℂ_[p] p).rootRadius^[n] τ : Set.Ioo (0 : ℝ) 1) : ℝ) := by
  have hL : 0 < -Real.log τ := neg_pos.2 (Real.log_neg τ.2.1 τ.2.2)
  have hR : 0 < -Real.log ρ := neg_pos.2 (Real.log_neg ρ.2.1 ρ.2.2)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hR hL) (inv_p_lt_one (p := p))
  refine ⟨N, ?_⟩
  rw [coe_iterate_rootRadius, Real.rpow_def_of_pos τ.2.1]
  rw [lt_div_iff₀ hL] at hN
  calc (ρ : ℝ) = Real.exp (Real.log ρ) := (Real.exp_log ρ.2.1).symm
    _ ≤ Real.exp (Real.log τ * (p : ℝ)⁻¹ ^ N) := Real.exp_le_exp.2 (by nlinarith)
end GroundTheory.PAdicHodge.WABridge
