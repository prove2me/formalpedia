-- Prove2me | Theorems.hex_35.hex_ee.Thm_GroundTheory_PAdicHodge_TeichLift_norm_ptE_sub_sharp_red_le
-- name    : GroundTheory.PAdicHodge.TeichLift.norm_ptE_sub_sharp_red_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:32:15.704018+00:00
-- url     : https://prove2.me/theorems/35eea63d-7262-52dd-acee-86956576a5cf
-- title:
--   Teich Lift: norm pt E sub sharp red le
-- statement:
--   The Teich Lift construction uses the norm pt E sub sharp red le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L488-L505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L488-L505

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

theorem GroundTheory.PAdicHodge.TeichLift.norm_ptE_sub_sharp_red_le {V : Γ} (hV : V ∈ T.int) :
    ‖T.ptE hξ V - T.ptSharp hξ (T.red V)‖ ≤ T.ptRad ξ := by sorry
