-- Prove2me | Theorems.hex_1a.hex_3e.Thm_KDistinctLB_theorem_5_4
-- name    : KDistinctLB.theorem_5_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:46.992166+00:00
-- url     : https://prove2.me/theorems/1a3eb876-296e-5521-9323-236574400ca7
-- title:
--   Theorem 5.4 — anti-concentration with $\Omega(n)$ singletons: $\Upsilon^-\mathcal X_{\le t}$ is $O(1/\sqrt n)$-anti-concentrated for $t\le cn/2$
-- statement:
--   Fix $c>0$, a block-size bound $b$ and $k\ge2$. There is $C$ such that the following holds. Let $M$ be the orbit of a partition of $[n]$ with at least $cn$ singletons and all blocks of size at most $b$, uniformly distributed, in the relaxed setting; responses are the $k$-subsets of $[n]$, $M_\rho=\{\mu:\rho\subseteq B$ for some $B\in\mu\}$ and $L^+_\mu=\{S:|S\cap B|\ge k$ for some $B\in\mu\}$. Then for every $t\le cn/2$, every $\rho$ and every $\phi\in\mathcal X_{\le t}$,
--   $$\|M_\rho\Upsilon^-\phi\|\le\frac C{\sqrt n}\,\|\Upsilon^-\phi\| .$$
--
--   Differences from the source:
--   - encoding: a partition of [n] into blocks (Definition 4.1) → an equivalence relation Setoid (Fin n); blocks are its classes, ℤ_q^μ is Quotient μ → ZMod q; reason: equivalence relations and partitions correspond bijectively
--   - encoding: O(·) / Ω(·) bounds → explicit constants quantified before n, q, the partition, the algorithm, t and the vectors, depending only on the quantities the statement treats as constants; reason: planning convention for asymptotic statements (BRIEF standing assumptions)
--   - generalization: 0 < γ < 1 (Definition 3.8) → any real γ ≥ 0; reason: the statement holds for every γ ≥ 0 by the same proof; this lets O(1/n)- and O(1/√n)-anti-concentration be stated for all n
--   - reading: largest block O(1), 2 ≤ k = O(1) → a block-size bound b and k ≥ 2 fixed before C; reason: the O(1) quantities are the constants C may depend on
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 32, Theorem 5.4

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_84.hex_09.Def_KDistinctLB_Knowledge
import Definitions.hex_98.hex_ca.Def_KDistinctLB_Partitions

open Classical

namespace KDistinctLB

/-- **Theorem 5.4** (Anti-concentration with singletons; arXiv:2604.05133v2, p. 32). For constants
`c > 0`, a block-size bound `b` and `k ≥ 2` there is `C` such that: if `M` is the orbit of a
partition with at least `c n` singletons and all blocks of size at most `b`, `R` the `k`-subsets,
`M_ρ = {μ : ρ ⊆ some block}` and `L⁺_μ = {S : |S ∩ B| ≥ k for some B ∈ μ}` (uniform distribution,
relaxed version), then `Υ⁻X_{≤t}` is `C/√n`-anti-concentrated for all `t ≤ cn/2`. -/
theorem theorem_5_4 :
    ∀ (c : ℝ), 0 < c → ∀ (b k : ℕ), 2 ≤ k → ∃ C : ℝ, 0 < C ∧
      ∀ (n q : ℕ) [NeZero q],
      ∀ μ₀ : Setoid (Fin n), c * n ≤ numBlocksOfSize μ₀ 1 → (∀ B, blockSize μ₀ B ≤ b) →
      ∀ t : ℕ, (t : ℝ) ≤ c * n / 2 → ∀ (ρ : KSub n k), ∀ φ ∈ Xle n q t,
        ‖app ((kEqOrbit (q := q) k μ₀).Mrho ρ)
            (app ((kEqOrbit (q := q) k μ₀).knowOp (Lminus (kEqKS k (orbit μ₀)))) φ)‖ ≤
          C / Real.sqrt n *
            ‖app ((kEqOrbit (q := q) k μ₀).knowOp (Lminus (kEqKS k (orbit μ₀)))) φ‖ := by sorry

end KDistinctLB
