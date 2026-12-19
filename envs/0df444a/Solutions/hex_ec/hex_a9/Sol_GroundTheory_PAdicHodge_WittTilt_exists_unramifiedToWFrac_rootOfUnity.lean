-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittTilt.exists_unramifiedToWFrac_rootOfUnity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:07:33.176873+00:00
-- url     : https://prove2.me/submissions/93f5a360-0882-4f67-adbf-5c447eff536b

import Mathlib
import Definitions.hex_90.hex_38.Def_GroundTheory_PAdicHodge_WACommon
import Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Theorems.hex_17.hex_c3.Thm_GroundTheory_PAdicHodge_WittTilt_unramifiedToWFrac_eq_iff
import Theorems.hex_43.hex_16.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_injective
import Theorems.hex_29.hex_5f.Thm_GroundTheory_PAdicHodge_ACris_iota_algebraMap
import Theorems.hex_fc.hex_bf.Thm_GroundTheory_PAdicHodge_AInf_map_teichmuller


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
open GroundTheory.PAdicHodge.WittTilt
open _root_.WittVector PhiGamma EigenWitt ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "W̄" => WittVector p (Fpbar p)
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
namespace GroundTheory.PAdicHodge.WittTilt
theorem _root_.solution {ζ : unramifiedClosure p} {m : ℕ} (hm : 0 < m)
    (hc : m.Coprime p) (hζ : ζ ^ m = 1) :
    ∃ a : Fpbar p, a ^ m = 1 ∧
      unramifiedToWFrac p ζ = algebraMap W̄ (WFrac p) (teichmuller p a) := by
  have hζ' : (ζ : PadicAlgCl p) ^ m = 1 := by rw [← IntermediateField.coe_pow, hζ]; rfl
  obtain ⟨a, ha, hθ⟩ := exists_fpbar_rootOfUnity hm hc hζ'
  refine ⟨a, ha, unramifiedToWFrac_eq_iff.2 (iotaPlus_injective (K := ℂ_[p]) (p := p) ?_)⟩
  rw [iotaPlus_unramifiedToBCrisPlus, iotaPlus_wittFpbarToBCrisPlus_algebraMap, wittToAInf,
    WittVector.map_teichmuller, ← iota_teichmuller_fpbar hm ha hθ hζ', iota_algebraMap]
end GroundTheory.PAdicHodge.WittTilt
