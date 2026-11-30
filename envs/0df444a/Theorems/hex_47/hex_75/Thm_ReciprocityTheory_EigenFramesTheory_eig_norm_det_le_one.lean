-- Prove2me | Theorems.hex_47.hex_75.Thm_ReciprocityTheory_EigenFramesTheory_eig_norm_det_le_one
-- name    : ReciprocityTheory.EigenFramesTheory.eig_norm_det_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:02:55.182829+00:00
-- url     : https://prove2.me/theorems/4775734b-b5b5-4a0f-873c-f22315bac9be
-- title:
--   Eigen Frames Theory: eig norm det le one
-- statement:
--   The Eigen Frames Theory construction uses the eig norm det le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/EigenFrames/EigenPf.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/EigenFrames/EigenPf.lean#L34-L40

import Mathlib
import Definitions.hex_89.hex_60.Def_ReciprocityTheory_EigenFrames_EigenSt
import Definitions.hex_65.hex_78.Def_ReciprocityTheory_EigenFrames_EigenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField
open ReciprocityTheory ReciprocityTheory.EigenFramesTheory

theorem ReciprocityTheory.EigenFramesTheory.eig_norm_det_le_one {p : ℕ} [Fact p.Prime] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ ℂ_[p]) (hM : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by sorry
