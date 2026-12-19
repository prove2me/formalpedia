-- Prove2me | Theorems.hex_3a.hex_1d.Thm_GroundTheory_PAdicHodge_WAFrac_piE_eq_natCast
-- name    : GroundTheory.PAdicHodge.WAFrac.piE_eq_natCast
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:08:50.670749+00:00
-- url     : https://prove2.me/theorems/3a1de209-c11a-568e-bdc0-152fa55f9e2e
-- title:
--   WAFrac: pi E eq nat Cast
-- statement:
--   The WAFrac construction uses the pi E eq nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFrobAnn.lean#L73-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WAFracFrobAnn.lean#L73-L80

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

theorem GroundTheory.PAdicHodge.WAFrac.piE_eq_natCast (σ : Set.Ioo (0 : ℝ) 1) : (𝓣).piE σ = (p : (𝓣).RobbaExt σ) := by sorry
