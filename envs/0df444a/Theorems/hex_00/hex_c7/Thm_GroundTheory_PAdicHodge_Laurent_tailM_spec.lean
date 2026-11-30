-- Prove2me | Theorems.hex_00.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_tailM_spec
-- name    : GroundTheory.PAdicHodge.Laurent.tailM_spec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:24:16.44533+00:00
-- url     : https://prove2.me/theorems/00c733c4-d7ff-4f83-9d75-5b4056850691
-- title:
--   Laurent: tail M spec
-- statement:
--   The Laurent construction uses the tail M spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaMittagLeffler.lean#L81-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaMittagLeffler.lean#L81-L87

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_b7.hex_1a.Def_GroundTheory_PAdicHodge_RobbaMittagLeffler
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
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent

theorem GroundTheory.PAdicHodge.Laurent.tailM_spec {c : ℤ → K} {ρ₁ ρ₂ ε : ℝ} (h1 : ConvergesAt c ρ₁) (h2 : ConvergesAt c ρ₂)
    (hε : 0 < ε) : ∀ n : ℤ, (tailM c ρ₁ ρ₂ ε : ℤ) < |n| →
      ‖c n‖ * ρ₁ ^ n ≤ ε ∧ ‖c n‖ * ρ₂ ^ n ≤ ε := by sorry
