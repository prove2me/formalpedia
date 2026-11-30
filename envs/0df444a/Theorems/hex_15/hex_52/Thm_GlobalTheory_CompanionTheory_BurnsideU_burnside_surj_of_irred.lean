-- Prove2me | Theorems.hex_15.hex_52.Thm_GlobalTheory_CompanionTheory_BurnsideU_burnside_surj_of_irred
-- name    : GlobalTheory.CompanionTheory.BurnsideU.burnside_surj_of_irred
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:51:19.29252+00:00
-- url     : https://prove2.me/theorems/15520371-3de1-4ef5-82db-c6ebd78f5e5f
-- title:
--   Burnside U: burnside surj of irred
-- statement:
--   The Burnside U construction uses the burnside surj of irred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfIrred.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfIrred.lean#L50-L59

import Mathlib
import Definitions.hex_06.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfIrred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u v
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BurnsideU

theorem GlobalTheory.CompanionTheory.BurnsideU.burnside_surj_of_irred {A : Type u} {V : Type v} [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : A →ₐ[ℂ] Module.End ℂ V)
    (hirr : ∀ W : Submodule ℂ V, (∀ h, ∀ w ∈ W, ρ h w ∈ W) → W = ⊥ ∨ W = ⊤) :
    Function.Surjective ρ := by sorry
