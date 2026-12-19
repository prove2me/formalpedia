-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.tendsto_tTildeExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:17:38.877638+00:00
-- url     : https://prove2.me/submissions/d733204a-f570-4d66-a2bc-4d38f288affa

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_6f.hex_22.Thm_GroundTheory_PAdicHodge_WAPeriodT_tendsto_logTail
import Theorems.hex_a1.hex_c8.Thm_GroundTheory_PAdicHodge_WAPeriodT_muBound_lt_one
import Theorems.hex_f0.hex_f6.Thm_GroundTheory_PAdicHodge_WAPeriodT_muBound_pos
import Theorems.hex_b7.hex_92.Thm_GroundTheory_PAdicHodge_WAPeriodT_extNorm_muA_le_bound
import Theorems.hex_cf.hex_3a.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_mul
import Theorems.hex_42.hex_1c.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_mul
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_a8.hex_35.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_succ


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
theorem _root_.solution (ρ : Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun N => awayToExt p ρ (∑ i ∈ Finset.range N, logCoeff p (i + 1) * muA p ε ^ (i + 1)))
      atTop (𝓝 (tTildeExt p ε ρ)) := by
  have h := (tendsto_const_nhds (x := awayToExt p ρ (muA p ε))).mul
    (tendsto_logTail (muBound_pos ε ρ) (muBound_lt_one hε hζ ρ) (extNorm_muA_le_bound ε ρ) 1)
  refine h.congr fun N => ?_
  rw [← map_mul, logPSum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ]
  ring
end GroundTheory.PAdicHodge.WAPeriodT
