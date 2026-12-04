-- Prove2me | Theorems.hex_47.hex_e2.Thm_GroundTheory_PAdicHodge_TeichLift_mult_next
-- name    : GroundTheory.PAdicHodge.TeichLift.mult_next
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:32:25.381624+00:00
-- url     : https://prove2.me/theorems/47e2f0c9-99c2-5f2e-8ac1-24aa3eec5639
-- title:
--   Teich Lift: mult next
-- statement:
--   The Teich Lift construction uses the mult next property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L336-L361
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L336-L361

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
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
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1} (hr : T.ptRad ξ < ρ0)

theorem GroundTheory.PAdicHodge.TeichLift.mult_next {y : T.RobbaExt ρ0} (hy : y ≠ 0)
    (hlt : ‖T.ptEval hξ hr.le y‖ < T.extNorm ρ0 (T.ptRadIoc hξ hr.le) y) :
    (T.divStep hξ hr.le y).next ≠ 0 ∧
      T.mult (T.divStep hξ hr.le y).next (T.ptRad ξ) = T.mult y (T.ptRad ξ) - 1 := by sorry
