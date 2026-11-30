-- Prove2me | Theorems.hex_01.hex_26.Thm_GroundTheory_PAdicHodge_PhiModule_IsStable_saturation
-- name    : GroundTheory.PAdicHodge.PhiModule.IsStable.saturation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:27:16.031121+00:00
-- url     : https://prove2.me/theorems/01262b60-3b2f-41c4-9f8e-955ddcb54595
-- title:
--   Is Stable: saturation
-- statement:
--   The Is Stable construction uses the saturation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopePhiSub.lean#L36-L41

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

theorem GroundTheory.PAdicHodge.PhiModule.IsStable.saturation [IsDomain R] {Φ : M →ₛₗ[φ] M} {N : Submodule R M} (h : IsStable Φ N)
    (hφ : Function.Injective φ) : IsStable Φ (saturation N) := by sorry
