-- Prove2me | solution 1 for GlobalTheory.T.statement_unavailable_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:26:32.692174+00:00
-- url     : https://prove2.me/submissions/400c674f-50ee-42c7-9d01-1b9977f5951f

import Mathlib
import Definitions.hex_69.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StatementUnavailableOne
import Definitions.hex_f6.hex_27.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_StatementUnavailableOneStatement
import Theorems.hex_a3.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_block_monogenic_of_residual_character


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (V C : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Field C] [CharZero C] [Algebra V C] [IsFractionRing V C] (emb : (E →+* C) → (𝓞 E →+* V)), (∀ s (a : 𝓞 E), algebraMap V C (emb s a) = s (a : E)) → Nat.card (E →+* C) = Module.finrank ℚ E → ∀ σ : E →+* C, ∃ π : 𝓞 E, (∀ s s' : E →+* C, (∀ a, ¬ IsUnit (emb s a - emb σ a)) → (∀ a, ¬ IsUnit (emb s' a - emb σ a)) → emb s π = emb s' π → s = s') ∧ ∀ f : (E →+* C) → V, (∀ s, (∃ a, IsUnit (emb s a - emb σ a)) → f s = 0) → ((∃ g : Polynomial V, ∀ s, (∀ a, ¬ IsUnit (emb s a - emb σ a)) → f s = g.eval (emb s π)) ↔ f ∈ Submodule.span V (Set.range fun a : 𝓞 E => fun s => emb s a)) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.block_monogenic_of_residual_character | exact GlobalTheory.CompanionTheory.Ar.Flat.block_monogenic_of_residual_character | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.block_monogenic_of_residual_character <;> assumption)
end _root_.GlobalTheory.T
