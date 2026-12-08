-- Prove2me | Theorems.hex_47.hex_d4.Thm_AHU_Automata_theorem_9_8
-- name    : AHU.Automata.theorem_9_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:30.070482+00:00
-- url     : https://prove2.me/theorems/47d47250-1b31-502b-a626-a2e55104d767
-- title:
--   Theorem 9.8 — the DFA of Algorithm 9.3 is in state j exactly when b₁⋯b_j is the longest prefix of y that is a suffix of the input
-- statement:
--   Let $y=b_1b_2\cdots b_l$, $l\ge1$, be a pattern over a finite alphabet $I$. Algorithm 9.3 constructs a DFA $M$ (no $\epsilon$-moves, at most one move per state and symbol) such that, for every input $a_1a_2\cdots a_k\in I^*$ ($k\ge0$) and every state $j\in\{0,\dots,l\}$: $(0,a_1a_2\cdots a_k)\vdash^*(j,\epsilon)$ if and only if $b_1b_2\cdots b_j$ is a suffix of $a_1a_2\cdots a_k$, but for no $i>j$ (with $i\le l$) is $b_1b_2\cdots b_i$ a suffix of $a_1a_2\cdots a_k$.
--
--   Differences from the source:
--   - encoding: states S = {0, 1, …, l} and 'for no i > j' → states and i range over Fin (l + 1); reason: b₁⋯b_i is defined only for i ≤ l; same instances
--   - encoding: b_{l+1}, a new symbol not in I → y[l]? = none, unequal to every some b; reason: Lean convention; Algorithm 9.3 only compares b with b_{l+1}
--   - encoding: I ∪ {ε} → Option I (none is ε); reason: Lean convention; same transition functions
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 9.8, p. 334

import Mathlib
import Definitions.hex_15.hex_f7.Def_AHU_Automata_NDFA
import Definitions.hex_bd.hex_39.Def_AHU_Automata_Algorithm93

namespace AHU.Automata

/-- **Theorem 9.8** (Aho, Hopcroft & Ullman 1974, p. 334): for a pattern `y = b₁⋯b_l`, `l ≥ 1`,
over a finite alphabet `I`, Algorithm 9.3 constructs a DFA `M` such that, for every input
`a₁a₂⋯a_k` (`k ≥ 0`) and every state `j ∈ {0, …, l}`, `(0, a₁a₂⋯a_k) ⊢* (j, ε)` if and only if
`b₁b₂⋯b_j` is a suffix of `a₁a₂⋯a_k`, but for no `i > j` is `b₁b₂⋯b_i` a suffix of
`a₁a₂⋯a_k`. -/
theorem theorem_9_8 {I : Type} [Fintype I] [DecidableEq I] (y : List I) (hy : 1 ≤ y.length) :
    (algorithm_9_3 y).IsDFA ∧
      ∀ (x : List I) (j : Fin (y.length + 1)),
        (algorithm_9_3 y).Reaches (0, x) (j, []) ↔
          (y.take j <:+ x ∧ ∀ i : Fin (y.length + 1), j < i → ¬ y.take i <:+ x) := by sorry

end AHU.Automata
