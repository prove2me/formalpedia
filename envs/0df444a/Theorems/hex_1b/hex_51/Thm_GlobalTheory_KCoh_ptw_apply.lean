-- Prove2me | Theorems.hex_1b.hex_51.Thm_GlobalTheory_KCoh_ptw_apply
-- name    : GlobalTheory.KCoh.ptw_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:37:27.850326+00:00
-- url     : https://prove2.me/theorems/1b5152c9-173e-4305-9cab-d1256b4d1a67
-- title:
--   KCoh: ptw apply
-- statement:
--   The KCoh construction uses the ptw apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsOneCocycleOnSubgroup.lean#L93-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsOneCocycleOnSubgroup.lean#L93-L94

import Mathlib
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsOneCocycleOnSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KCoh
variable {R : Type*} [CommRing R] {G : Type*} [Group G]
variable {M M' M'' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']

theorem GlobalTheory.KCoh.ptw_apply (S : Type*) (β : M →ₗ[R] M' →ₗ[R] M'') (f : S → M) (f' : S → M') (s : S) :
    ptw S β f f' s = β (f s) (f' s) := by sorry

attribute [defeq] GlobalTheory.KCoh.ptw_apply
