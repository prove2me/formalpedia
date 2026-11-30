-- Prove2me | Theorems.hex_1b.hex_24.Thm_GlobalTheory_TraceDualHom_mem_of_forall_rat_functional
-- name    : GlobalTheory.TraceDualHom.mem_of_forall_rat_functional
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:40:28.969332+00:00
-- url     : https://prove2.me/theorems/1b249aa4-0878-4562-ab23-95e4be949226
-- title:
--   Trace Dual Hom: mem of forall rat functional
-- statement:
--   The Trace Dual Hom construction uses the mem of forall rat functional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DifferentSmulMemOfTraceIntegral.lean#L61-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DifferentSmulMemOfTraceIntegral.lean#L61-L92

import Mathlib
import Definitions.hex_33.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DifferentSmulMemOfTraceIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.TraceDualHom

theorem GlobalTheory.TraceDualHom.mem_of_forall_rat_functional (E : Type) [Field E] [NumberField E] (a : ℕ)
    (A : Submodule (𝓞 E) (Fin a → E)) (hfg : A.FG)
    (hA : Submodule.span E (A : Set (Fin a → E)) = ⊤) (z : Fin a → E)
    (hz : ∀ φ : (Fin a → E) →ₗ[ℚ] ℚ, (∀ x ∈ A, ∃ m : ℤ, φ x = m) → ∃ m : ℤ, φ z = m) :
    z ∈ A := by sorry
