-- Prove2me | Theorems.hex_15.hex_77.Thm_GroundTheory_PAdicHodge_TeichLift_exists_start_point
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_start_point
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:46:02.110372+00:00
-- url     : https://prove2.me/theorems/1577573f-1901-50b2-adf9-a1461b613c64
-- title:
--   Teich Lift: exists start point
-- statement:
--   The Teich Lift construction uses the exists start point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ConvergesAtOfNormLeSeq.lean#L38-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ConvergesAtOfNormLeSeq.lean#L38-L233

import Mathlib
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_33.hex_5e.Def_GroundTheory_PAdicHodge_ConvergesAtOfNormLeSeq
import Theorems.hex_03.hex_14.Thm_GroundTheory_PAdicHodge_TeichLift_isPrimOne_ptElt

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
open Laurent Filter Topology UniformSpace Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable [IsAlgClosed L] {ρ0 : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.TeichLift.exists_start_point {x : T.RobbaExt ρ0} (hx : x ≠ 0) {r : ℝ} (h : 0 < r ∧ r < ρ0)
    (hm : 1 ≤ T.mult x r) :
    ∃ (c : L) (hc0 : c ≠ 0) (hc1 : ‖c‖ < 1) (hrad : T.ptRad (T.ptElt hc1.le) = r),
      ‖T.ptEval (T.isPrimOne_ptElt hc0 hc1) (hrad.trans_le h.2.le) x‖ <
        T.extNorm ρ0 ⟨r, h.1, h.2.le⟩ x := by sorry
