-- Prove2me | Theorems.hex_35.hex_98.Thm_GroundTheory_PAdicHodge_Laurent_cmul_eq_sum_of_support
-- name    : GroundTheory.PAdicHodge.Laurent.cmul_eq_sum_of_support
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:21:59.982043+00:00
-- url     : https://prove2.me/theorems/3598b921-97e4-5a79-ac70-e986a90f8a59
-- title:
--   Laurent: cmul eq sum of support
-- statement:
--   The Laurent construction uses the cmul eq sum of support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L82-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaDivision.lean#L82-L87

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_84.hex_ea.Def_GroundTheory_PAdicHodge_RobbaDivision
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
open Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {a b : ℤ → K} {ρ : ℝ}

theorem GroundTheory.PAdicHodge.Laurent.cmul_eq_sum_of_support {P : ℤ → K} {A B : ℤ} (hs : ∀ n, n < A ∨ B < n → P n = 0)
    (x : ℤ → K) (m : ℤ) : cmul x P m = ∑ i ∈ Finset.Icc (m - B) (m - A), x i * P (m - i) := by sorry
