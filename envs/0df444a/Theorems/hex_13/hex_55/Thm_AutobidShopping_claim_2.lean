-- Prove2me | Theorems.hex_13.hex_55.Thm_AutobidShopping_claim_2
-- name    : AutobidShopping.claim_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:59.366765+00:00
-- url     : https://prove2.me/theorems/13550f1f-6064-5591-83aa-7fd18d9b08a6
-- title:
--   Claim 2 — at an autobidding equilibrium, expected welfare covers expected revenue
-- statement:
--   For every instance, every cap $A$, each payment rule $M\in\{GSP,VCG\}$ and every autobidding equilibrium $(\alpha,\pi)$ (Definition 1) with bids $b=\alpha v$, $\mathrm{Wel}(\pi)\ge\mathrm{Rev}^M(\pi)$, where $\mathrm{Rev}^M(\pi)=\sum_{i=1}^n P^M_i(\pi,b)$ is the total expected revenue.
--
--   Differences from the source:
--   - encoding: bidders [n], items [m], ranks 1..nm; Ω = the permutations of the nm items; π a probability distribution over Ω → 0-based Fin n, Fin m and ranks Fin (n*m); Alloc n m = Fin (n*m) ≃ Fin n × Fin m; π : Alloc n m → ℝ with π ≥ 0 and Σ π = 1; reason: Lean convention; the same objects (Ω is finite, so a distribution is a nonnegative weight function summing to 1)
--   - generalization: n, m, K ≥ 1 and implicitly K ≤ nm (a(k) is only defined for k ≤ nm) → any n, m, K ∈ ℕ; the click-through rate of a rank beyond K is 0 (ctr); reason: for n, m, K ≥ 1 and K ≤ nm the model is exactly the paper's; the extra instances are degenerate (no bidders or items, unusable slots)
--   - reading: c_1 ≥ ⋯ ≥ c_K with c_1 ≤ 1 (WLOG, p. 5); c_K ≥ 0 left implicit → Antitone c and 0 ≤ c_k ≤ 1 for every k (IsInstance); reason: click-through rates are nonnegative; Lemma 2's layered sums use c_k − c_{k+1} ≥ 0 with c_{K+1} = 0; with monotonicity this is c_1 ≤ 1 and c_K ≥ 0
--   - generalization: the cap A is 'a sufficiently large number relative to the instance parameters' (p. 8) → every cap A (A ≥ 1 where existence is claimed); reason: the arguments never use the size of A; every sufficiently large cap is covered
-- source:
--   Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Claim 2, p. 13

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments
import Definitions.hex_cf.hex_53.Def_AutobidShopping_Equilibrium

namespace AutobidShopping

open Finset

/-- **Claim 2** (Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored
Shopping, arXiv:2602.21966v2, Claim 2, p. 13). Inside the proof of Theorem 3: for an autobidding
equilibrium `(α, π)` (Definition 1) of a position auction with payment rule `M ∈ {GSP, VCG}`,
`Wel(π) ≥ Rev^M(π)`, where `Rev^M(π) = Σ_{i=1}^n P^M_i(π, b)` is the total expected revenue and
`b = αv` are the equilibrium bids.

**Formalization Note.** `Wel(π) = E_{a∼π}[Wel(a)]` is `expect π (welfare v c)`, and
`P^M_i(π, b)` is `expPayment M c (uniformBids α v) π i`. Stated for every cap `A` and both payment
rules. -/
theorem claim_2 {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (A : ℝ) (M : Mechanism) (α : Fin n → ℝ) (π : Alloc n m → ℝ)
    (hEq : IsAutobidEq v c A M α π) :
    ∑ i : Fin n, expPayment M c (uniformBids α v) π i ≤ expect π (welfare v c) := by sorry

end AutobidShopping
