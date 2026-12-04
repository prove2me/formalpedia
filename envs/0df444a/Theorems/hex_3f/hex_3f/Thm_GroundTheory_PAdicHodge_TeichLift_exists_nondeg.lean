-- Prove2me | Theorems.hex_3f.hex_3f.Thm_GroundTheory_PAdicHodge_TeichLift_exists_nondeg
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_nondeg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:32:21.951144+00:00
-- url     : https://prove2.me/theorems/3f3ffff8-1bf2-51f8-9934-cf7b53e550fb
-- title:
--   Teich Lift: exists nondeg
-- statement:
--   The Teich Lift construction uses the exists nondeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L363-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L363-L411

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

theorem GroundTheory.PAdicHodge.TeichLift.exists_nondeg {x : T.RobbaExt ρ0} (hx : x ≠ 0) :
    ∃ J : ℕ, (J : ℤ) ≤ T.mult x (T.ptRad ξ) ∧
      (∀ j ≤ J, T.tay hξ hr.le x j ≠ 0 ∧
        T.ptRad ξ ^ j * T.extNorm ρ0 (T.ptRadIoc hξ hr.le) (T.tay hξ hr.le x j) =
          T.extNorm ρ0 (T.ptRadIoc hξ hr.le) x) ∧
      (∀ j < J, ‖T.ptEval hξ hr.le (T.tay hξ hr.le x j)‖ <
        T.extNorm ρ0 (T.ptRadIoc hξ hr.le) (T.tay hξ hr.le x j)) ∧
      ‖T.ptEval hξ hr.le (T.tay hξ hr.le x J)‖ =
        T.extNorm ρ0 (T.ptRadIoc hξ hr.le) (T.tay hξ hr.le x J) := by sorry
