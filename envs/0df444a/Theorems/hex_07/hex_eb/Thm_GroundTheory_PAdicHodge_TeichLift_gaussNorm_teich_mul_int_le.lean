-- Prove2me | Theorems.hex_07.hex_eb.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_teich_mul_int_le
-- name    : GroundTheory.PAdicHodge.TeichLift.gaussNorm_teich_mul_int_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:06:04.602418+00:00
-- url     : https://prove2.me/theorems/07ebdcd6-84d0-4d7c-9a3e-ca172238f1fa
-- title:
--   Teich Lift: gauss Norm teich mul int le
-- statement:
--   The Teich Lift construction uses the gauss Norm teich mul int le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointDiv.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaPointDiv.lean#L35-L39

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ξ : T.int} (hξ : T.IsPrimOne ξ)

theorem GroundTheory.PAdicHodge.TeichLift.gaussNorm_teich_mul_int_le {z : L} {V : Γ} (hV : V ∈ T.int) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) : gaussNorm (T.zcoeff (T.teich z * V)) ρ ≤ ‖z‖ := by sorry
