-- Prove2me | Theorems.hex_45.hex_6d.Thm_BlackBoxContracts_claim_4_4
-- name    : BlackBoxContracts.claim_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:31.295194+00:00
-- url     : https://prove2.me/theorems/456ddbdb-8a12-5654-920c-dbf1677e37cc
-- title:
--   Claim 4.4 (proof of Proposition 4.1) — an MNE of the Table 2 instance with principal utility (23/4 + (2n−1)/√n)/9 ≥ √n/9
-- statement:
--   For every $n\ge1$, in the instance of Proposition 4.1, the vector $\alpha_x=\alpha_y=0$, $\alpha_i=4/(9n)$ is a contract, and the product distribution in which every agent of $[2n]$ acts with probability $1$ and $x,y$ act independently with probability $1/2$ is an MNE of it with principal utility $\frac19(\frac234+\frac{2n-1}{\sqrt n})\ge\frac{\sqrt n}9$.
--
--   Differences from the source:
--   - reading: an MNE with principal utility Ω(√n) → the MNE of the proof, its exact principal utility (23/4 + (2n − 1)/√n)/9 and the bound ≥ √n/9; reason: the proof (pp. 20–21) gives this MNE and value
--   - encoding: agents {x, y} ∪ [2n], one action each → Agents2 n = Fin 2 ⊕ Fin (2n), x = inl 0, y = inl 1, j ∈ [2n] as inr (j − 1), owner = id; [n] = first n elements of [2n]; reason: relabeling; same instance
-- source:
--   arXiv:2511.19358v1, Claim 4.4 (proof of Proposition 4.1), p. 20

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
import Definitions.hex_53.hex_fd.Def_BlackBoxContracts_Instances

set_option autoImplicit false

namespace BlackBoxContracts

/-- **Claim 4.4** (proof of Proposition 4.1, arXiv:2511.19358v1, pp. 20–21). There exists a MNE that
achieves a principal utility of `Ω(√n)`.

The MNE of the proof, for every `n ≥ 1`: under the contract `α_x = α_y = 0`, `α_i = 4/(9n)`
(`i ∈ [2n]`), the product distribution in which every agent of `[2n]` acts with probability `1` and
`x`, `y` act independently with probability `1/2` (each set `[2n] ∪ Y`, `Y ⊆ {x, y}`, has probability
`1/4`) is a mixed Nash equilibrium, the principal's utility is
`(1/4 · 4 + 1/2 · 6 + 1/4 · 7 + (2n − 1)/√n) · 1/9 = (23/4 + (2n − 1)/√n)/9`, and this is at least
`√n/9`. -/
theorem claim_4_4 (n : ℕ) (hn : 1 ≤ n) :
    IsContract (claim44Contract n) ∧
    ∃ D : PMF (Finset (Agents2 n)),
      (∀ S, D S = if (∀ j : Fin (2 * n), Sum.inr j ∈ S) then (1 / 4 : ENNReal) else 0) ∧
      (table2Model n).IsMNE (claim44Contract n) D ∧
      (table2Model n).principalUtilD (claim44Contract n) D =
        (23 / 4 + (2 * (n : ℝ) - 1) / Real.sqrt n) / 9 ∧
      Real.sqrt n / 9 ≤ (table2Model n).principalUtilD (claim44Contract n) D := by sorry

end BlackBoxContracts
