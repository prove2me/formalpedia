-- Prove2me | Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
-- name    : GroundTheory.PAdicHodge.PhiModule.UnitOrd.map_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:18:50.172628+00:00
-- url     : https://prove2.me/theorems/0883eff1-0043-42ca-961f-fc089b91661d
-- title:
--   Unit Ord: map pow
-- statement:
--   The Unit Ord construction uses the map pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L134-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiModule.lean#L134-L137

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

theorem GroundTheory.PAdicHodge.PhiModule.UnitOrd.map_pow (a : Rˣ) (n : ℕ) : v.ord (a ^ n) = n * v.ord a := by sorry
