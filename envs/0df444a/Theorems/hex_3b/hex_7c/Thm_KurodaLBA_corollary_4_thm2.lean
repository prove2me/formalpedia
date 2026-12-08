-- Prove2me | Theorems.hex_3b.hex_7c.Thm_KurodaLBA_corollary_4_thm2
-- name    : KurodaLBA.corollary_4_thm2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:59.896957+00:00
-- url     : https://prove2.me/theorems/3b7c8313-68f0-583e-9012-6c58d540f406
-- title:
--   Corollary 4 (to Theorem 2): the DLBA-accepted languages over an alphabet form a Boolean algebra
-- statement:
--   For every finite alphabet $V_1$, the class of languages $L\subseteq V_1^*$ accepted by deterministic linear-bounded automata is a Boolean algebra of subsets of $V_1^*$: it contains $\emptyset$ and $V_1^*$ and is closed under complement in $V_1^*$, intersection and union.
--
--   Differences from the source:
--   - reading: 'the class of languages' (a single class) → one class of subsets of V₁* for each finite alphabet V₁ (α : Type, [Fintype α]); reason: complement is taken 'in V₁*' (p. 219), so the Boolean algebra is one of subsets of V₁* for a fixed V₁
--   - encoding: an automaton with vocabulary V ⊇ V₁ accepts L ⊆ V₁* → ∃ finite Γ, injective ι : α → Γ and M over Γ with accepted(M) = {ι(w) | w ∈ L}; reason: the inclusion V₁ ⊆ V is an injection; absolute acceptance (strings over V outside V₁* are not accepted) as defined on p. 209; same instances
-- source:
--   Kuroda, Inform. Control 7 (1964), Corollary 4 (to Theorem 2), p. 220

import Mathlib
import Definitions.hex_b0.hex_d4.Def_KurodaLBA_Acceptance

namespace KurodaLBA

/-- Corollary 4 (to Theorem 2) (p. 220), Kuroda, Inform. Control 7 (1964): for each finite
alphabet `V₁`, the class of languages `L ⊆ V₁*` accepted by deterministic linear-bounded
automata forms a Boolean algebra of subsets of `V₁*`: it contains `∅` and `V₁*` and is closed
under complement in `V₁*`, intersection and union. -/
theorem corollary_4_thm2 (α : Type) [Fintype α] :
    DLBAAccepts (⊥ : Language α) ∧ DLBAAccepts (⊤ : Language α) ∧
      (∀ L : Language α, DLBAAccepts L → DLBAAccepts Lᶜ) ∧
      (∀ L₁ L₂ : Language α, DLBAAccepts L₁ → DLBAAccepts L₂ → DLBAAccepts (L₁ ⊓ L₂)) ∧
      (∀ L₁ L₂ : Language α, DLBAAccepts L₁ → DLBAAccepts L₂ → DLBAAccepts (L₁ ⊔ L₂)) := by sorry

end KurodaLBA
