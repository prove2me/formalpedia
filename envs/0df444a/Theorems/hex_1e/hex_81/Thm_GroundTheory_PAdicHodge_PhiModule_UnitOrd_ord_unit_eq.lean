-- Prove2me | Theorems.hex_1e.hex_81.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_ord_unit_eq
-- name    : GroundTheory.PAdicHodge.PhiModule.UnitOrd.ord_unit_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:13:11.043922+00:00
-- url     : https://prove2.me/theorems/1e81a2f2-bd3f-4167-b953-48cff312d596
-- title:
--   Unit Ord: ord unit eq
-- statement:
--   The Unit Ord construction uses the ord unit eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L139-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L139-L141

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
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
open GroundTheory.PAdicHodge.PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open GroundTheory.PAdicHodge.PhiModule.UnitOrd
variable (v : UnitOrd R φ)

theorem GroundTheory.PAdicHodge.PhiModule.UnitOrd.ord_unit_eq {x y : R} (hx : IsUnit x) (hy : IsUnit y) (h : x = y) :
    v.ord hx.unit = v.ord hy.unit := by sorry
