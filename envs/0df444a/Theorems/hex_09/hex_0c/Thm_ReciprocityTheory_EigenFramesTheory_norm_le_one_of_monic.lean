-- Prove2me | Theorems.hex_09.hex_0c.Thm_ReciprocityTheory_EigenFramesTheory_norm_le_one_of_monic
-- name    : ReciprocityTheory.EigenFramesTheory.norm_le_one_of_monic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:34:32.004758+00:00
-- url     : https://prove2.me/theorems/090cda5e-97ff-4752-9797-60be54176a30
-- title:
--   Eigen Frames Theory: norm le one of monic
-- statement:
--   The Eigen Frames Theory construction uses the norm le one of monic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/EigenFrames/EigenPf.lean#L10-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/EigenFrames/EigenPf.lean#L10-L32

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

theorem ReciprocityTheory.EigenFramesTheory.norm_le_one_of_monic {p : ℕ} [Fact p.Prime] {f : Polynomial ℤ} (hf : f.Monic) {y : ℂ_[p]}
    (h : Polynomial.eval₂ (Int.castRingHom ℂ_[p]) y f = 0) : ‖y‖ ≤ 1 := by sorry
