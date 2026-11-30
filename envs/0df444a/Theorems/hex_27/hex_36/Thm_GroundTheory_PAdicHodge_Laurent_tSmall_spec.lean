-- Prove2me | Theorems.hex_27.hex_36.Thm_GroundTheory_PAdicHodge_Laurent_tSmall_spec
-- name    : GroundTheory.PAdicHodge.Laurent.tSmall_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:40:50.172114+00:00
-- url     : https://prove2.me/theorems/2736250a-3b39-4a7e-b85a-102eade91e18
-- title:
--   Laurent: t Small spec
-- statement:
--   The Laurent construction uses the t Small spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaUnitApprox.lean#L165-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaUnitApprox.lean#L165-L179

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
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
variable {r s s' μ q' : ℝ} {n₀ : ℕ} {t : ℤ → K}

theorem GroundTheory.PAdicHodge.Laurent.tSmall_spec (hr : 0 < r) (hc : ConvergesAt t r) (hμ : gaussNorm t r ≤ μ) {ρ : ℝ}
    (hρ : r ≤ ρ) (hρ1 : ρ < 1) : ConvergesAt (tSmall t) ρ ∧ gaussNorm (tSmall t) ρ ≤ max μ ρ := by sorry
