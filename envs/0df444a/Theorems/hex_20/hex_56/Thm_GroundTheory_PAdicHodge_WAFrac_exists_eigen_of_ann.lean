-- Prove2me | Theorems.hex_20.hex_56.Thm_GroundTheory_PAdicHodge_WAFrac_exists_eigen_of_ann
-- name    : GroundTheory.PAdicHodge.WAFrac.exists_eigen_of_ann
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:08:48.509654+00:00
-- url     : https://prove2.me/theorems/20569055-48db-5204-938f-6db2b2bd26cc
-- title:
--   WAFrac: exists eigen of ann
-- statement:
--   The WAFrac construction uses the exists eigen of ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFrobAnn.lean#L107-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFrobAnn.lean#L107-L188

import Mathlib
import Definitions.hex_18.hex_84.Def_GroundTheory_PAdicHodge_AnnNormAcrisToAnnPosBig
import Definitions.hex_a5.hex_8c.Def_GroundTheory_PAdicHodge_WAFracGlue
import Definitions.hex_e0.hex_d9.Def_GroundTheory_PAdicHodge_WAFracFrobAnn
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_b6.hex_6f.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_extFrob
import Theorems.hex_d1.hex_85.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_res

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
set_option maxHeartbeats 3200000

theorem GroundTheory.PAdicHodge.WAFrac.exists_eigen_of_ann (N : ℕ) (Y : (𝓣).Ann ρ1 (inRad p ρ1))
    (hY : (𝓣).annNorm _ _ (circRad p ρ1)
      (frobCirc p ρ1 Y - (p : (𝓣).Ann _ _) ^ N * resCirc p ρ1 Y) = 0) :
    ∃ g : (𝓣).RobbaExt ρ1, (𝔽).extFrob ρ1 g = (p : (𝓣).RobbaExt _) ^ N *
        (𝓣).res ((𝔽).powRadius_le_self ρ1) g ∧ (𝓣).toAnn ρ1 (inRad p ρ1) g = Y := by sorry
