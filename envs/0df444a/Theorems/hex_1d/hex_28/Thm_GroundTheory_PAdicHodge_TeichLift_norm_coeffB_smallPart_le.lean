-- Prove2me | Theorems.hex_1d.hex_28.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeffB_smallPart_le
-- name    : GroundTheory.PAdicHodge.TeichLift.norm_coeffB_smallPart_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:13:10.715075+00:00
-- url     : https://prove2.me/theorems/1d282e48-5325-4aa1-b154-00c7c5421a09
-- title:
--   Teich Lift: norm coeff B small Part le
-- statement:
--   The Teich Lift construction uses the norm coeff B small Part le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L123-L125

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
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
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.norm_coeffB_smallPart_le {θ : ℝ} (hθ : 0 < θ) (b : T.B) (n : ℤ) :
    ‖T.coeffB (T.smallPart θ b) n‖ ≤ ‖T.coeffB b n‖ := by sorry
