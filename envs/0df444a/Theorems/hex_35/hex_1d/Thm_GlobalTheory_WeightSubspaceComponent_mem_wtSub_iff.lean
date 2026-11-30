-- Prove2me | Theorems.hex_35.hex_1d.Thm_GlobalTheory_WeightSubspaceComponent_mem_wtSub_iff
-- name    : GlobalTheory.WeightSubspaceComponent.mem_wtSub_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:21:43.361161+00:00
-- url     : https://prove2.me/theorems/351db3bb-62a0-53ee-ad90-76b34c3bda2a
-- title:
--   Weight Subspace Component: mem wt Sub iff
-- statement:
--   The Weight Subspace Component construction uses the mem wt Sub iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeightComponentMem.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeightComponentMem.lean#L9-L14

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_2c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeightComponentMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.WeightSubspaceComponent
open Formalism.BasicNotions.TH

theorem GlobalTheory.WeightSubspaceComponent.mem_wtSub_iff {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (act : Mat p q →ₗ[ℂ] Module.End ℂ V) (μ : Ix p q → ℚ) (x : V) :
    x ∈ wtSub act μ ↔ ∀ a, act (Eab a a) x = ((μ a : ℚ) : ℂ) • x := by sorry
