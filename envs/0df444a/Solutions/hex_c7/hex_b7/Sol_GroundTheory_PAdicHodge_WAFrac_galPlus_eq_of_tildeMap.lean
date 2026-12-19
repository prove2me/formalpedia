-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.galPlus_eq_of_tildeMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:11:49.238152+00:00
-- url     : https://prove2.me/submissions/26c30c6c-a5cc-4640-9634-561aa4aabc58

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
import Theorems.hex_df.hex_63.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_gal_smul
import Theorems.hex_43.hex_16.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_injective
import Theorems.hex_de.hex_5f.Thm_GroundTheory_PAdicHodge_WAEval_iota_extMap
import Theorems.hex_03.hex_0e.Thm_GroundTheory_PAdicHodge_WAPeriodT_iota_awayToExt_padic
import Theorems.hex_ae.hex_6d.Thm_GroundTheory_PAdicHodge_WAPeriodT_padicToTilde_eq_ofRad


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
  {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution {z : (𝓣).RobbaTilde} {b : BCrisPlus ℂ_[p] p}
    (hι : ∀ (ρ : Set.Ioo (0 : ℝ) 1) (hρ : (p : ℝ)⁻¹ < ρ) (w : (𝓣).RobbaExt ρ),
      (𝓣).ofRad ρ w = z → iotaPlus ℂ_[p] p b = iota p hρ w)
    (hz : ∃ w : (𝓣).RobbaExt (rhoMid p), (𝓣).ofRad (rhoMid p) w = z)
    (σ : Gal(PadicAlgCl p/K)) {q : ℚ_[p]} (hq : (galIso σ).tildeMap z = padicToTilde p q * z) :
    σ • b = algebraMap ℚ_[p] (BCrisPlus ℂ_[p] p) q * b := by
  obtain ⟨w, hw⟩ := hz
  apply iotaPlus_injective (K := ℂ_[p]) (p := p)
  rw [iotaPlus_gal_smul, map_mul, iotaPlus_algebraMap_padic, hι (rhoMid p) inv_p_lt_rhoMid w hw,
    ← iota_extMap inv_p_lt_rhoMid σ w]
  have e : (galIso σ).extMap (rhoMid p) w =
      awayToExt p (rhoMid p) (wittFpbarToAway p (padicToWFrac p q)) * w := by
    apply (𝓣).ofRad_injective (rhoMid p)
    rw [← TeichLift.TeichIso.tildeMap_ofRad, hw, hq, map_mul, ← padicToTilde_eq_ofRad, hw]
  rw [e, map_mul, iota_awayToExt_padic]
end GroundTheory.PAdicHodge.WAFrac
