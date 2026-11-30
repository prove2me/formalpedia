-- Prove2me | Theorems.hex_0c.hex_29.Thm_GlobalTheory_ThK_Dbl_Contin_exists_finset_separating
-- name    : GlobalTheory.ThK.Dbl.Contin.exists_finset_separating
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:33:08.279685+00:00
-- url     : https://prove2.me/theorems/0c297930-354a-536c-bf7a-7f165a41fa17
-- title:
--   Contin: exists finset separating
-- statement:
--   The Contin construction uses the exists finset separating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetSeparating.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinsetSeparating.lean#L7-L26

import Mathlib
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ee.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetSeparating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Contin

theorem GlobalTheory.ThK.Dbl.Contin.exists_finset_separating {M I : Type} [AddCommGroup M] [Module ℂ M]
    (V : Submodule ℂ M) [FiniteDimensional ℂ V] (ev : I → M →ₗ[ℂ] ℂ)
    (hsep : ∀ v ∈ V, (∀ i, ev i v = 0) → v = 0) :
    ∃ P : Finset I, ∀ v ∈ V, (∀ i ∈ P, ev i v = 0) → v = 0 := by sorry
