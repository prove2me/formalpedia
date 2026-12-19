-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.iota_extFrob_tTildeExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:29:11.258225+00:00
-- url     : https://prove2.me/submissions/edc9842e-6e93-4da5-9c75-07da90d924ea

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_2d.hex_9e.Thm_GroundTheory_PAdicHodge_WAPeriodT_logOnePlus_congr
import Theorems.hex_1e.hex_8b.Thm_GroundTheory_PAdicHodge_WAPeriodT_one_add_pow_sub_one_mem
import Theorems.hex_c3.hex_45.Thm_GroundTheory_PAdicHodge_WAPeriodT_extFrob_awayToExt
import Theorems.hex_a1.hex_d9.Thm_GroundTheory_PAdicHodge_WAPeriodT_toBDeRhamPlus_phiAway_muA
import Theorems.hex_47.hex_79.Thm_GroundTheory_PAdicHodge_WAPeriodT_map_tTildeExt
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_b6.hex_6f.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_extFrob
import Theorems.hex_d4.hex_9a.Thm_GroundTheory_PAdicHodge_WAEval_iota_awayToExt
import Theorems.hex_ce.hex_14.Thm_GroundTheory_PAdicHodge_logOnePlus_pow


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
open GroundTheory.PAdicHodge.WAPeriodT
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace Laurent WAEval Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => IsLocalRing.maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
include hε hζ
namespace GroundTheory.PAdicHodge.WAPeriodT
theorem _root_.solution {ρ : Set.Ioo (0 : ℝ) 1}
    (hρ : (p : ℝ)⁻¹ < ((frob ℂ_[p] p).powRadius ρ : ℝ)) :
    iota p hρ ((frob ℂ_[p] p).extFrob ρ (tTildeExt p ε ρ)) = p * fontaineT ε hε := by
  have hk := one_add_pow_sub_one_mem (muBdR_mem hε) p
  have hw : toBDeRhamPlus (normInteger ℂ_[p]) p (ACris.phiAway ℂ_[p] p (muA p ε)) ∈ 𝔪 := by
    rw [toBDeRhamPlus_phiAway_muA]; exact hk
  have h := map_tTildeExt hε hζ ρ ((iota p hρ).comp ((frob ℂ_[p] p).extFrob ρ)) (ACris.phiAway ℂ_[p] p)
    (fun a => by rw [RingHom.comp_apply, extFrob_awayToExt, iota_awayToExt]) hw
  rw [RingHom.comp_apply] at h
  rw [h, logOnePlus_congr (toBDeRhamPlus_phiAway_muA ε) hw hk, logOnePlus_pow (muBdR_mem hε) p hk]
  rfl
end GroundTheory.PAdicHodge.WAPeriodT
