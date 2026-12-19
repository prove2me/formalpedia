-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.bcrisToAnn_periodTPlus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:33:40.99341+00:00
-- url     : https://prove2.me/submissions/e1674320-bbb0-462b-bd9d-3c274cb01a9a

import Mathlib
import Definitions.hex_a3.hex_9b.Def_GroundTheory_PAdicHodge_WAFracBridge
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Definitions.hex_34.hex_72.Def_GroundTheory_PAdicHodge_WAFracNorm
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
import Definitions.hex_d8.hex_c9.Def_GroundTheory_PAdicHodge_WAFracLemmaO
import Theorems.hex_d5.hex_c8.Thm_GroundTheory_PAdicHodge_WAFrac_exists_bCrisPlus_ann
import Theorems.hex_43.hex_16.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_injective
import Theorems.hex_65.hex_03.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_periodTPlus
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_d1.hex_85.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_res
import Theorems.hex_2d.hex_a4.Thm_GroundTheory_PAdicHodge_WAPeriodT_iotaTildeFun_tTilde
import Theorems.hex_05.hex_29.Thm_GroundTheory_PAdicHodge_WAPeriodT_ofRad_tTildeExt
import Theorems.hex_69.hex_26.Thm_GroundTheory_PAdicHodge_WAPeriodT_tildeFrob_tTilde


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
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WABridge WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
include hε hζ
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0} (hσ : (p : ℝ)⁻¹ ≤ σ0)
    (h0 : (ρ0 : ℝ) ≤ radTwo p) {ρ' : Set.Ioo (0 : ℝ) 1} (hρ' : (ρ0 : ℝ) ≤ ρ') (w : (𝓣).RobbaExt ρ')
    (hw : (𝓣).ofRad ρ' w = tTilde p ε) :
    bcrisToAnn hσ (periodTPlus hε) = (𝓣).toAnn ρ0 σ0 ((𝓣).res hρ' w) := by
  have hy : (frob ℂ_[p] p).tildeFrob (tTilde p ε) = (p : (𝓣).RobbaTilde) ^ (0 + 1) * tTilde p ε := by
    rw [zero_add, pow_one]; exact tildeFrob_tTilde hε hζ
  obtain ⟨-, b, -, hι, hann⟩ := exists_bCrisPlus_ann 0 (tTilde p ε) hy
  have hbt : b = periodTPlus hε := by
    apply iotaPlus_injective (K := ℂ_[p]) (p := p)
    rw [hι (rhoMid p) inv_p_lt_rhoMid (tTildeExt p ε (rhoMid p)) (ofRad_tTildeExt hε hζ (rhoMid p)),
      iotaPlus_periodTPlus, ← iotaTildeFun_ofRad inv_p_lt_rhoMid, ofRad_tTildeExt hε hζ,
      iotaTildeFun_tTilde hε hζ]
  rw [← hbt]
  exact hann ρ0 σ0 hσ h0 ρ' hρ' w hw
end GroundTheory.PAdicHodge.WAFrac
