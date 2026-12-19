-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.annRes_awayToAnn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:08:14.121574+00:00
-- url     : https://prove2.me/submissions/2f3e4a51-493c-4f40-81cc-813117bd73df

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Theorems.hex_ca.hex_4a.Thm_GroundTheory_PAdicHodge_TeichLift_annRes_coeAnn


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
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {ρ1 : Set.Ioo (0 : ℝ) 1} {σ1 : Set.Ioc (0 : ℝ) ρ1} (h : (ρ1 : ℝ) ≤ ρ0)
  (hs : (σ0 : ℝ) ≤ σ1) (hσ : (p : ℝ)⁻¹ ≤ σ0)
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (z : 𝔸) :
    (𝓣).annRes h hs (awayToAnn ρ0 σ0 z) = awayToAnn ρ1 σ1 z := by
  rw [awayToAnn, RingHom.comp_apply, (𝓣).annRes_coeAnn]
  rfl
end GroundTheory.PAdicHodge.WAFrac
