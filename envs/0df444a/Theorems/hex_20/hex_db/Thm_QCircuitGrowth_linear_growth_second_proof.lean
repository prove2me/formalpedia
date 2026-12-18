-- Prove2me | Theorems.hex_20.hex_db.Thm_QCircuitGrowth_linear_growth_second_proof
-- name    : QCircuitGrowth.linear_growth_second_proof
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:04.923+00:00
-- url     : https://prove2.me/theorems/20db4a03-1eae-589d-9d58-2967682f7311
-- title:
--   Section III — almost every $k$-block gate has complexity $>\lfloor ck\rfloor$ for $1\le k\le 2^{2n}$ (corrected: $k\ge1$)
-- statement:
--   **Linear growth of exact quantum circuit complexity.** There is an absolute constant $c>0$ with the following property. Let $n\ge2$, let $B$ be an architecture whose one-block set $U^B(1)$ contains every two-qubit gate, and let $1\le k\le 2^{2n}$. Then for almost every $x\in SU(4)^{k|B|}$ with respect to the Haar measure,
--
--   $$C\big(F_k(x)\big)>\lfloor ck\rfloor,$$
--
--   i.e. the set $\{x : C(F_k(x))\le\lfloor ck\rfloor\}$ has measure zero. Here $C$ is the exact complexity: the least number of two-qubit gates whose product is exactly the gate.
--
--   This is the paper's main result: the complexity of gates built from random circuits of $k$ blocks grows linearly in $k$ until $k$ is exponential in $n$.
--
--   **Formalization Note** $C$ takes values in $\mathbb N\cup\{\infty\}$, and the Haar measure on $SU(4)^{k|B|}$ is the product of normalized Haar measures on $SU(4)$.
--
--   Differences from the source:
--   - correction: for all k ≤ 2^{2n} → for all k with 1 ≤ k ≤ 2^{2n}; reason: boundary convention: r = ⌊log₂ k⌋ is undefined at k = 0, and at k = 0 the claim fails (U^B(0) = {𝟙}, so d^B(0) = 0 and C(F_0) = 0 = ⌊c·0⌋); the paper's k counts blocks, so k ≥ 1 is the intended domain; excluded case: k = 0 only
--   - reading: n-qubit gates built from two-qubit gates; 'as long as U^B(1) contains all two-qubit gates'; 'c (and c_1, c_2) is a constant' → hypotheses 2 ≤ n and TwoQubitGates n ⊆ U^B(1); the constant is quantified before n, B and k; reason: the standing assumptions of Section III (p. 2); a constant depending on n or B would make 'linear growth' vacuous
--   - reading: 'zero measure' / 'almost all x' on SU(4)^m (measure not named) → the Haar probability measure on SU(4)^m: product of m normalized Haar measures on SU(4); reason: the random circuits draw each two-qubit gate from SU(4); Haar measure is the standard law, and the null sets are the same for every measure with a smooth positive density
--   - encoding: complexity C(g) ∈ ℕ (exists for n ≥ 2) → C(g) ∈ ℕ∞, ⊤ when g is no finite product of two-qubit gates; reason: avoids the sInf ∅ = 0 convention; for n ≥ 2 every gate of SU(2^n) has finite C(g), so no instance changes
--   - encoding: ⌊ck⌋ → Nat.floor (c·k); reason: c k ≥ 0, so the natural floor is the integer floor
-- source:
--   Zhi Li, Short Proofs of Linear Growth of Quantum Circuit Complexity, arXiv:2205.05668v1, Section III (second proof), p. 2; abstract and Section I, p. 1

import Mathlib
import Definitions.hex_b3.hex_fc.Def_QCircuitGrowth_Gates

open MeasureTheory

namespace QCircuitGrowth

/-- Section III, second proof (arXiv:2205.05668v1, p. 2): linear growth of exact circuit complexity.
There is a constant `c > 0` such that for every `n ≥ 2`, every architecture `B` whose one-block set
`U^B(1)` contains all two-qubit gates, and every `1 ≤ k ≤ 2^{2n}`, almost every
`x ∈ SU(4)^{k|B|}` (Haar measure) gives a gate `F_k(x)` of exact complexity greater than `⌊c k⌋`. -/
theorem linear_growth_second_proof :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ B : Architecture n, TwoQubitGates n ⊆ UB B 1 →
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 ^ (2 * n) →
        haarProd (k * B.size) {x | complexity (F B k x) ≤ (⌊c * k⌋₊ : ℕ∞)} = 0 := by sorry

end QCircuitGrowth
