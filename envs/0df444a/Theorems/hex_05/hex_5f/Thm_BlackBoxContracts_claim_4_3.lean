-- Prove2me | Theorems.hex_05.hex_5f.Thm_BlackBoxContracts_claim_4_3
-- name    : BlackBoxContracts.claim_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:24.009272+00:00
-- url     : https://prove2.me/theorems/055f45ec-528a-56dd-852e-eec35423cf20
-- title:
--   Claim 4.3 (proof of Proposition 4.1) — in the Table 2 instance no PNE gives the principal more than 6.5
-- statement:
--   For every $n\ge1$, in the binary-action instance of Proposition 4.1 (reward of Table 2, $c_x=c_y=0$, $c_i=2/(3n)$), every contract $\alpha$ and every PNE $S$ of $\alpha$ satisfy $(1-\sum_i\alpha_i)f(S)\le 13/2$.
--
--   Differences from the source:
--   - encoding: agents {x, y} ∪ [2n], one action each → Agents2 n = Fin 2 ⊕ Fin (2n), x = inl 0, y = inl 1, j ∈ [2n] as inr (j − 1), owner = id; [n] = first n elements of [2n]; reason: relabeling; same instance
-- source:
--   arXiv:2511.19358v1, Claim 4.3 (proof of Proposition 4.1), p. 20

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
import Definitions.hex_53.hex_fd.Def_BlackBoxContracts_Instances

set_option autoImplicit false

namespace BlackBoxContracts

/-- **Claim 4.3** (proof of Proposition 4.1, arXiv:2511.19358v1, p. 20). No PNE achieves a principal
utility of more than `6.5`: in the binary-action instance of Proposition 4.1 (agents `{x, y} ∪ [2n]`,
reward of Table 2, `c_x = c_y = 0`, `c_i = 2/(3n)`), for every `n ≥ 1`, every contract `α` and every
pure Nash equilibrium `S` of `α`, `(1 − ∑_i α_i) f(S) ≤ 13/2`. -/
theorem claim_4_3 (n : ℕ) (hn : 1 ≤ n) (α : Agents2 n → ℝ) (S : Finset (Agents2 n))
    (hα : IsContract α) (hS : (table2Model n).IsPNE α S) :
    (table2Model n).principalUtil α S ≤ 13 / 2 := by sorry

end BlackBoxContracts
