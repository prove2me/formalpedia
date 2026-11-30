-- Prove2me | Theorems.hex_21.hex_9c.Thm_GroundTheory_PAdicHodge_PhiModule_finite_subquot
-- name    : GroundTheory.PAdicHodge.PhiModule.finite_subquot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:48:25.41791+00:00
-- url     : https://prove2.me/theorems/219c3923-97c8-55c7-b378-d3cde1235fb7
-- title:
--   Phi Module: finite subquot
-- statement:
--   The Phi Module construction uses the finite subquot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L298-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L298-L301

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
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
variable {Φ : M →ₛₗ[φ] M} {N N' : Submodule R M}

theorem GroundTheory.PAdicHodge.PhiModule.finite_subquot [IsDomain R] [IsBezout R] [Module.Free R M] [Module.Finite R M]
    [Module.IsTorsionFree R (M ⧸ N')] : Module.Finite R (N' ⧸ inSub N N') := by sorry
