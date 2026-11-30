-- Prove2me | Theorems.hex_01.hex_b9.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_ptExt
-- name    : GroundTheory.PAdicHodge.TeichLift.extNorm_ptExt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:48:45.411129+00:00
-- url     : https://prove2.me/theorems/01b950f3-2536-5b82-96e8-ebf12f7c7d3b
-- title:
--   Teich Lift: ext Norm pt Ext
-- statement:
--   The Teich Lift construction uses the ext Norm pt Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitOfRadOfMultEqZero.lean#L279-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitOfRadOfMultEqZero.lean#L279-L284

import Mathlib
import Definitions.hex_3e.hex_58.Def_GroundTheory_PAdicHodge_ExistsIsRootForallNormPowMulLe
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
include hξ

theorem GroundTheory.PAdicHodge.TeichLift.extNorm_ptExt {ρ0 : Set.Ioo (0 : ℝ) 1} (ρ : Set.Ioc (0 : ℝ) ρ0) :
    T.extNorm ρ0 ρ (T.ξExt ξ ρ0) = max (T.ptRad ξ) ρ := by sorry
