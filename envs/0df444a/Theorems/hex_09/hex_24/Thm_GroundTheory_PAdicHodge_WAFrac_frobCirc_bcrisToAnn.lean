-- Prove2me | Theorems.hex_09.hex_24.Thm_GroundTheory_PAdicHodge_WAFrac_frobCirc_bcrisToAnn
-- name    : GroundTheory.PAdicHodge.WAFrac.frobCirc_bcrisToAnn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:08:49.28833+00:00
-- url     : https://prove2.me/theorems/092427ef-7ec9-5540-8ae5-bd1f44a004af
-- title:
--   WAFrac: frob Circ bcris To Ann
-- statement:
--   The WAFrac construction uses the frob Circ bcris To Ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFrobAnn.lean#L199-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFrobAnn.lean#L199-L205

import Mathlib
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open Laurent Filter Topology UniformSpace
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma ACris WAPeriodT
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔽" => frob ℂ_[p] p
variable (p) (ρ1 : Set.Ioo (0 : ℝ) 1)
variable {p}
variable (hσ : (p : ℝ)⁻¹ ≤ ((inRad p ρ1 : Set.Ioc (0 : ℝ) ρ1) : ℝ))
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.WAFrac.frobCirc_bcrisToAnn (x : BCrisPlus ℂ_[p] p) :
    frobCirc p ρ1 (bcrisToAnn hσ x) = bcrisToAnn (inv_p_le_circ ρ1 hσ) (phiPlus ℂ_[p] p x) := by sorry
