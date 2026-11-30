-- Prove2me | Theorems.hex_00.hex_65.Thm_GroundTheory_PAdicHodge_TeichLift_ofCoeff_coeff
-- name    : GroundTheory.PAdicHodge.TeichLift.ofCoeff_coeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T13:01:13.873945+00:00
-- url     : https://prove2.me/theorems/0065bfe1-7edd-51d8-a4fb-bf450ce1be75
-- title:
--   Teich Lift: of Coeff coeff
-- statement:
--   The Teich Lift construction uses the of Coeff coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaTeich.lean#L259-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaTeich.lean#L259-L259

import Mathlib
import Definitions.hex_c2.hex_46.Def_GroundTheory_PAdicHodge_ExtRobbaTeich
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
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open Ideal
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CharP L p]
  [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.ofCoeff_coeff (x : Γ) : T.ofCoeff (T.coeff x) = x := by sorry
