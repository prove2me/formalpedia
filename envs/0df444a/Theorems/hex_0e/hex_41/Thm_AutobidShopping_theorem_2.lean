-- Prove2me | Theorems.hex_0e.hex_41.Thm_AutobidShopping_theorem_2
-- name    : AutobidShopping.theorem_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:20:10.602018+00:00
-- url     : https://prove2.me/theorems/0e41a4af-40b9-5d66-9300-8a56b87a5aec
-- title:
--   Theorem 2 — a smoothed autobidding equilibrium exists for every ε > 0
-- statement:
--   For every instance, cap $A\ge1$, payment rule $M\in\{GSP,VCG\}$ and $\varepsilon>0$ there exists $\alpha^{(\varepsilon)}\in[1,A]^n$ such that for every bidder $i$: $V^\varepsilon_i(\alpha^{(\varepsilon)})\ge P^{M,\varepsilon}_i(\alpha^{(\varepsilon)})-\varepsilon m$, and if $V^\varepsilon_i(\alpha^{(\varepsilon)})>P^{M,\varepsilon}_i(\alpha^{(\varepsilon)})$ then $\alpha^{(\varepsilon)}_i=A$.
--
--   Differences from the source:
--   - encoding: bidders [n], items [m], ranks 1..nm; Ω = the permutations of the nm items; π a probability distribution over Ω → 0-based Fin n, Fin m and ranks Fin (n*m); Alloc n m = Fin (n*m) ≃ Fin n × Fin m; π : Alloc n m → ℝ with π ≥ 0 and Σ π = 1; reason: Lean convention; the same objects (Ω is finite, so a distribution is a nonnegative weight function summing to 1)
--   - generalization: n, m, K ≥ 1 and implicitly K ≤ nm (a(k) is only defined for k ≤ nm) → any n, m, K ∈ ℕ; the click-through rate of a rank beyond K is 0 (ctr); reason: for n, m, K ≥ 1 and K ≤ nm the model is exactly the paper's; the extra instances are degenerate (no bidders or items, unusable slots)
--   - reading: c_1 ≥ ⋯ ≥ c_K with c_1 ≤ 1 (WLOG, p. 5); c_K ≥ 0 left implicit → Antitone c and 0 ≤ c_k ≤ 1 for every k (IsInstance); reason: click-through rates are nonnegative; Lemma 2's layered sums use c_k − c_{k+1} ≥ 0 with c_{K+1} = 0; with monotonicity this is c_1 ≤ 1 and c_K ≥ 0
--   - generalization: the cap A is 'a sufficiently large number relative to the instance parameters' (p. 8) → every cap A (A ≥ 1 where existence is claimed); reason: the arguments never use the size of A; every sufficiently large cap is covered
--   - encoding: E_ξ over ξ ∼ U[0,ε]^{nm}; the valid allocation under b̃ is unique with probability 1 → (ε^{nm})⁻¹ ∫ over the box [0,ε]^{nm} (Lebesgue measure), with the valid allocation sortedAlloc b̃ chosen by a fixed deterministic tie-break; reason: ties lie on finitely many hyperplanes, a null set (pp. 9–10), so the tie-break changes no expectation
-- source:
--   Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Theorem 2, pp. 9–10

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments
import Definitions.hex_b1.hex_89.Def_AutobidShopping_Smoothed

namespace AutobidShopping

/-- **Theorem 2** (Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in
Sponsored Shopping, arXiv:2602.21966v2, Theorem 2, pp. 9–10). For any `ε > 0` there exists a
vector `α(ε) ∈ [1, A]^n` that is a smoothed autobidding equilibrium: for every bidder `i`,
`V^ε_i(α(ε)) ≥ P^{M,ε}_i(α(ε)) − εm`, and `V^ε_i(α(ε)) > P^{M,ε}_i(α(ε))` implies
`α(ε)_i = A`.

**Formalization Note.** Every instance (`IsInstance`, which includes the paper's `c_1 ≤ 1` used
for the `εm` slack), every cap `A ≥ 1` and both payment rules. The expectations are over
`ξ ∼ U[0, ε]^{nm}` with a fixed deterministic tie-break inside the integral (ties are a null set),
see `Definitions.Def_AutobidShopping_Smoothed`. Both conditions hold for the same `α(ε)`. -/
theorem theorem_2 {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (A : ℝ) (hA : 1 ≤ A) (M : Mechanism) (ε : ℝ) (hε : 0 < ε) :
    ∃ α : Fin n → ℝ, IsSmoothedEq v c A M ε α := by sorry

end AutobidShopping
