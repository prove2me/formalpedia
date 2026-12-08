-- Prove2me | Theorems.hex_24.hex_45.Thm_KurodaLBA_remark_p210
-- name    : KurodaLBA.remark_p210
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:42.022804+00:00
-- url     : https://prove2.me/theorems/2445e544-1e3b-5a99-8881-3b00b7a44c8a
-- title:
--   Remark (Section 1, p. 210): terminal rules A → a — every noncontracting grammar has an equivalent one in which terminals occur only in rules A → a
-- statement:
--   For every context-sensitive grammar $G$ in the Section 1 sense (noncontracting: $|\varphi|\le|\psi|$ for every rule $\varphi\to\psi$) over a finite terminal alphabet, there is a noncontracting grammar $G'$ with $L(G')=L(G)$ in which no rule involves a terminal symbol except rules of the form $A\to a$ ($A$ a nonterminal, $a$ a terminal): every rule of $G'$ is either $A\to a$ or has only nonterminals on both sides. Moreover $G'$ is of every order $n$ of which $G$ is (Definition 1).
--
--   Differences from the source:
--   - reading: 'context-sensitive grammar' in Section 1 → Grammar.IsNoncontracting (every rule φ → ψ has |φ| ≤ |ψ|); reason: the convention of p. 210: grammars with |ψ| ≥ |φ| are 'also called context-sensitive' in Section 1
--   - reading: each rule g → ḡ has g = φχψ, ḡ = φωψ with 'a string χ in V_N' (p. 207) → χ is a nonempty string of nonterminals (Grammar.rule_shape); reason: with χ = I a rule could rewrite strings of terminals only, which the definition is meant to exclude; the inventory (def-grammar) reads χ as nonempty; strict context-sensitive rules χ₁Aχ₂ → χ₁ωχ₂ have this shape
--   - generalization: the restriction can be imposed 'without affecting its generative capacity' → additionally: for every n, if G is of order n then so is G′; reason: the proof of Lemma 1 (p. 210) uses the restriction on an order n grammar, so order preservation is part of how the remark is applied; the Lean conclusion contains the source's conclusion
-- source:
--   Kuroda, Inform. Control 7 (1964), Remark (Section 1, p. 210): terminal rules A → a, p. 210

import Mathlib
import Definitions.hex_af.hex_6e.Def_KurodaLBA_Grammar
import Definitions.hex_15.hex_37.Def_KurodaLBA_Noncontracting
import Definitions.hex_c8.hex_ae.Def_KurodaLBA_Order

namespace KurodaLBA

/-- Remark (Section 1, p. 210), Kuroda, Inform. Control 7 (1964): every context-sensitive
(noncontracting) grammar `G` has an equivalent noncontracting grammar `G'` in which no rule
involves a terminal symbol except rules `A → a` (`A` a nonterminal, `a` a terminal); `G'` is of
every order `n` that `G` is of. -/
theorem remark_p210 {α : Type} [Fintype α] (G : Grammar α) (hG : G.IsNoncontracting) :
    ∃ G' : Grammar α, G'.IsNoncontracting ∧ G'.language = G.language ∧
      (∀ r ∈ G'.rules,
        (∃ (A : G'.N) (a : α), r = ([Sum.inr A], [Sum.inl a])) ∨
          ∀ x ∈ r.1 ++ r.2, ∃ B : G'.N, x = Sum.inr B) ∧
      ∀ n : ℕ, G.HasOrder n → G'.HasOrder n := by sorry

end KurodaLBA
