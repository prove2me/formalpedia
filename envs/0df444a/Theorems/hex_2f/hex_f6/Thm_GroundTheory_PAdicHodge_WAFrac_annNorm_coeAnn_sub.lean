-- Prove2me | Theorems.hex_2f.hex_f6.Thm_GroundTheory_PAdicHodge_WAFrac_annNorm_coeAnn_sub
-- name    : GroundTheory.PAdicHodge.WAFrac.annNorm_coeAnn_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:09:11.89547+00:00
-- url     : https://prove2.me/theorems/2ff66e0d-cd41-54fd-a193-02c31aa9f0ac
-- title:
--   WAFrac: ann Norm coe Ann sub
-- statement:
--   The WAFrac construction uses the ann Norm coe Ann sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFrobAnn.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFrobAnn.lean#L82-L85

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

theorem GroundTheory.PAdicHodge.WAFrac.annNorm_coeAnn_sub (r : AnnRad ρ1 (inRad p ρ1)) (a b : (𝓣).Econ ρ1) :
    (𝓣).annNorm ρ1 (inRad p ρ1) r ((𝓣).coeAnn a - (𝓣).coeAnn b) =
      (𝓣).extNorm ρ1 (annIoc r) ((a : (𝓣).RobbaExt ρ1) - b) := by sorry
