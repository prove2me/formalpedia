-- Prove2me | Theorems.hex_3a.hex_e1.Thm_GroundTheory_PAdicHodge_Robba_norm_coeff_le_norm1
-- name    : GroundTheory.PAdicHodge.Robba.norm_coeff_le_norm1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:45:38.776153+00:00
-- url     : https://prove2.me/theorems/3ae1443e-1997-5558-a743-6c565f0967c7
-- title:
--   Robba: norm coeff le norm1
-- statement:
--   The Robba construction uses the norm coeff le norm1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaAmice.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/RobbaAmice.lean#L31-L32

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_30.hex_f3.Def_GroundTheory_PAdicHodge_RobbaLazard
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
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
open GroundTheory.PAdicHodge.Robba

theorem GroundTheory.PAdicHodge.Robba.norm_coeff_le_norm1 {f : Robba K} (hf : f ∈ bounded K) (n : ℤ) : ‖f.coeff n‖ ≤ norm1 f := by sorry
