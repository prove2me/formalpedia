-- Prove2me | Theorems.hex_1d.hex_ea.Thm_ReciprocityTheory_MultiplicativeHeights_sb_posSq_eq
-- name    : ReciprocityTheory.MultiplicativeHeights.sb_posSq_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T01:45:38.145416+00:00
-- url     : https://prove2.me/theorems/1dea3a8d-bf9f-5509-92a8-cc3d18db2d2f
-- title:
--   Multiplicative Heights: sb pos Sq eq
-- statement:
--   The Multiplicative Heights construction uses the sb pos Sq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/ShareBallB.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/ShareBallB.lean#L70-L73

import Definitions.hex_35.hex_0d.Def_ReciprocityTheory_SemistableReduction_ShareBallA
import Definitions.hex_33.hex_86.Def_ReciprocityTheory_SemistableReduction_ShareBallB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Matrix

theorem ReciprocityTheory.MultiplicativeHeights.sb_posSq_eq (p : ℕ) {r : ℕ} (u : Fin r → ℂ) : posSq p u = normSq (sbDp p r *ᵥ u) := by sorry
