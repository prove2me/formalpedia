-- Prove2me | Theorems.hex_25.hex_c2.Thm_KurodaLBA_remark_p220_strong
-- name    : KurodaLBA.remark_p220_strong
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:58.481416+00:00
-- url     : https://prove2.me/theorems/25c229f1-5c59-5aab-9fbf-544fc06b4b69
-- title:
--   Remark (Section 2, p. 220): a language is DLBA-accepted iff it is strongly representable
-- statement:
--   For every finite alphabet $V_1$ and $L\subseteq V_1^*$: $L$ is accepted by some deterministic linear-bounded automaton if and only if $L$ is strongly representable, i.e. some deterministic linear-bounded automaton $M$ accepts $L$ with $L(M,L,\Sigma)=L(M,\omega)=\emptyset$. Hence the class of languages accepted by deterministic linear-bounded automata equals the class of strongly representable languages.
--
--   Differences from the source:
--   - encoding: an automaton with vocabulary V ⊇ V₁ accepts L ⊆ V₁* → ∃ finite Γ, injective ι : α → Γ and M over Γ with accepted(M) = {ι(w) | w ∈ L}; reason: the inclusion V₁ ⊆ V is an injection; absolute acceptance (strings over V outside V₁* are not accepted) as defined on p. 209; same instances
--   - encoding: 'the class 𝔏₁′ is actually the same as the class of languages strongly representable' → for every L ⊆ V₁*, DLBAAccepts L ↔ IsStronglyRepresentable L; reason: equality of two classes of languages is membership equivalence for every language
-- source:
--   Kuroda, Inform. Control 7 (1964), Remark (Section 2, p. 220): strong representability, p. 220

import Mathlib
import Definitions.hex_b0.hex_d4.Def_KurodaLBA_Acceptance
import Definitions.hex_eb.hex_d5.Def_KurodaLBA_StronglyRepresentable

namespace KurodaLBA

/-- Remark (Section 2, p. 220), Kuroda, Inform. Control 7 (1964) — strong representability: a
language is accepted by a deterministic linear-bounded automaton if and only if it is strongly
representable (some deterministic `M` accepts it with `L(M, L, Σ) = L(M, ω) = ∅`). -/
theorem remark_p220_strong {α : Type} [Fintype α] (L : Language α) :
    DLBAAccepts L ↔ IsStronglyRepresentable L := by sorry

end KurodaLBA
