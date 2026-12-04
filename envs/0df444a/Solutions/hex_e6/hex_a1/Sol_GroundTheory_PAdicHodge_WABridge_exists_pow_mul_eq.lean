-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.exists_pow_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:20:43.524639+00:00
-- url     : https://prove2.me/submissions/9275bb2a-0ab7-48ee-9edf-7422065e0819

import Mathlib
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge
import Theorems.hex_0b.hex_3d.Thm_GroundTheory_PAdicHodge_WABridge_exists_eq_zpow_mul_of_gn_le
import Theorems.hex_5c.hex_ac.Thm_GroundTheory_PAdicHodge_WABridge_gn_radA_natCast_p
import Theorems.hex_84.hex_07.Thm_GroundTheory_PAdicHodge_WABridge_radA_lt_one
import Theorems.hex_52.hex_0a.Thm_GroundTheory_PAdicHodge_WABridge_radA_pos
import Theorems.hex_e6.hex_6f.Thm_GroundTheory_PAdicHodge_WAEval_coe_pUnit
import Theorems.hex_a8.hex_75.Thm_GroundTheory_PAdicHodge_WittTilt_gn_mul
import Theorems.hex_ad.hex_24.Thm_GroundTheory_PAdicHodge_WittTilt_gn_nonneg
import Theorems.hex_f6.hex_85.Thm_GroundTheory_PAdicHodge_WittTilt_gn_pow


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
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma Laurent ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution {z : 𝔸} {j N : ℕ} (hz : gn ℂ_[p] p (radA p) z ≤ radA p ^ N) :
    ∃ d ∈ ACrisZero ℂ_[p] p, (p : 𝔸) ^ j * z = (p : 𝔸) ^ N * d := by
  have h : gn ℂ_[p] p (radA p) ((p : 𝔸) ^ j * z) ≤ radA p ^ (N : ℤ) := by
    rw [gn_mul (K := ℂ_[p]) (p := p) radA_pos radA_lt_one, gn_pow (K := ℂ_[p]) (p := p) radA_pos
      radA_lt_one, gn_radA_natCast_p, zpow_natCast]
    exact (mul_le_of_le_one_left (gn_nonneg (K := ℂ_[p]) (p := p) radA_pos _)
      (pow_le_one₀ radA_pos.le radA_lt_one.le)).trans hz
  obtain ⟨d, hd, he⟩ := exists_eq_zpow_mul_of_gn_le h
  refine ⟨d, hd, ?_⟩
  rw [he, zpow_natCast, Units.val_pow_eq_pow_val, coe_pUnit, map_natCast]
end GroundTheory.PAdicHodge.WABridge
