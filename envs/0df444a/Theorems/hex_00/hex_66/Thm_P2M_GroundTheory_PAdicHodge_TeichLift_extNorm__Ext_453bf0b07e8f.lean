-- Prove2me | Theorems.hex_00.hex_66.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_extNorm__Ext_453bf0b07e8f
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_extNorm__Ext_453bf0b07e8f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T05:32:23.953323+00:00
-- url     : https://prove2.me/theorems/00663110-306c-5685-ae6b-eb221327fa3b
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift ext Norm  Ext 453bf0b07e8f: P2 M Ground Theory PAdic Hodge Teich Lift ext Norm  Ext 453bf0b07e8f
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift ext Norm  Ext 453bf0b07e8f construction uses the P2 M Ground Theory PAdic Hodge Teich Lift ext Norm  Ext 453bf0b07e8f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L215-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaRoot.lean#L215-L220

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
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
include hξ

theorem P2M_GroundTheory_PAdicHodge_TeichLift_extNorm__Ext_453bf0b07e8f (σ : Set.Ioc (0 : ℝ) ρ0) :
    T.extNorm ρ0 σ (T.ξExt ξ ρ0) = max (T.ptRad ξ) σ := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«extNorm_ξExt» := P2M_GroundTheory_PAdicHodge_TeichLift_extNorm__Ext_453bf0b07e8f
