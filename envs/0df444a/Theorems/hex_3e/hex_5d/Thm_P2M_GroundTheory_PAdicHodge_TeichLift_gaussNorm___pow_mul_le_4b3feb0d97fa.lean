-- Prove2me | Theorems.hex_3e.hex_5d.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_gaussNorm___pow_mul_le_4b3feb0d97fa
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_gaussNorm___pow_mul_le_4b3feb0d97fa
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:34:42.995128+00:00
-- url     : https://prove2.me/theorems/3e5dc7b6-835f-56a7-84e5-ff5963171dce
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift gauss Norm   pow mul le 4b3feb0d97fa: P2 M Ground Theory PAdic Hodge Teich Lift gauss Norm   pow mul le 4b3feb0d97fa
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift gauss Norm   pow mul le 4b3feb0d97fa construction uses the P2 M Ground Theory PAdic Hodge Teich Lift gauss Norm   pow mul le 4b3feb0d97fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedBridge.lean#L86-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedBridge.lean#L86-L92

import Mathlib
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Definitions.hex_ab.hex_d3.Def_GroundTheory_PAdicHodge_ExtRobbaFixedSum
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}

theorem P2M_GroundTheory_PAdicHodge_TeichLift_gaussNorm___pow_mul_le_4b3feb0d97fa {x : Γ} {Θ : ℝ} (hx : T.DigLe x Θ) (hΘ : 0 ≤ Θ) (M : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) : gaussNorm (T.zcoeff (T.π ^ M * x)) r ≤ r ^ M * Θ := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«gaussNorm_π_pow_mul_le» := P2M_GroundTheory_PAdicHodge_TeichLift_gaussNorm___pow_mul_le_4b3feb0d97fa
