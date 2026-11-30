-- Prove2me | Theorems.hex_01.hex_e7.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_dvd__Ext_iff_normPtExt_0ba10d363bbc
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_dvd__Ext_iff_normPtExt_0ba10d363bbc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:30:11.75756+00:00
-- url     : https://prove2.me/theorems/01e7a4e0-bcb0-428f-99ae-d7cf23a17b26
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift dvd  Ext iff norm Pt Ext 0ba10d363bbc: P2 M Ground Theory PAdic Hodge Teich Lift dvd  Ext iff norm Pt Ext 0ba10d363bbc
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift dvd  Ext iff norm Pt Ext 0ba10d363bbc construction uses the P2 M Ground Theory PAdic Hodge Teich Lift dvd  Ext iff norm Pt Ext 0ba10d363bbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitOfRadOfMultEqZero.lean#L258-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitOfRadOfMultEqZero.lean#L258-L264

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

theorem P2M_GroundTheory_PAdicHodge_TeichLift_dvd__Ext_iff_normPtExt_0ba10d363bbc {ρ0 : Set.Ioo (0 : ℝ) 1} (x : T.RobbaExt ρ0) :
    T.ξExt ξ ρ0 ∣ x ↔ T.normPtExt hξ ρ0 ∣ x := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«dvd_ξExt_iff_normPtExt» := P2M_GroundTheory_PAdicHodge_TeichLift_dvd__Ext_iff_normPtExt_0ba10d363bbc
