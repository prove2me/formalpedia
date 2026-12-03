-- Prove2me | Theorems.hex_45.hex_6d.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_idx__Ext_2d3ff2ec444e
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_idx__Ext_2d3ff2ec444e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:32:23.288763+00:00
-- url     : https://prove2.me/theorems/456d843b-783a-5ef9-b703-b3dc1b45ef0c
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift idx  Ext 2d3ff2ec444e: P2 M Ground Theory PAdic Hodge Teich Lift idx  Ext 2d3ff2ec444e
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift idx  Ext 2d3ff2ec444e construction uses the P2 M Ground Theory PAdic Hodge Teich Lift idx  Ext 2d3ff2ec444e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L194-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L194-L202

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
include hξ

theorem P2M_GroundTheory_PAdicHodge_TeichLift_idx__Ext_2d3ff2ec444e {ρ0 : Set.Ioo (0 : ℝ) 1} (hr : T.ptRad ξ < ρ0) :
    T.lowIdx (T.ξExt ξ ρ0) (T.ptRad ξ) = 0 ∧ T.highIdx (T.ξExt ξ ρ0) (T.ptRad ξ) = 1 := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«idx_ξExt» := P2M_GroundTheory_PAdicHodge_TeichLift_idx__Ext_2d3ff2ec444e
