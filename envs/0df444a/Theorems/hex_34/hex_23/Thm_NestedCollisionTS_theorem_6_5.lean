-- Prove2me | Theorems.hex_34.hex_23.Thm_NestedCollisionTS_theorem_6_5
-- name    : NestedCollisionTS.theorem_6_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:11:59.848024+00:00
-- url     : https://prove2.me/theorems/342336f2-6aa9-5d12-adde-8cb0ed334206
-- title:
--   Theorem 6.5 — a quantum algorithm with Θ(N^{2/(2ℓ+1)} N₀^{1/(2ℓ+1)}) queries solves ℓ-Nested Collision Finding (corrected: M a sufficiently large polynomial of N)
-- statement:
--   **Theorem 6.5** (arXiv:2602.23763v3, p. 27). For every $\ell\ge2$ there is a quantum algorithm that uses $\Theta(N^{2/(2\ell+1)}N_0^{1/(2\ell+1)})$ queries and solves $\ell$-Nested Collision Finding with constant probability, provided $N_0=\Omega(N^{1/\ell})$ and $N_0=O(N^{3/(\ell-1)})$.
--
--   Lean: $c_1,c_2>0$ are given, with $c_1N^{1/\ell}\le N_0\le c_2N^{3/(\ell-1)}$. Then there are $p>0$, $C\ge1$, an exponent $a$ and $N_*$ with the following property: for every $N=2^n\ge N_*$, $N_0=2^{n_0}$ in the window, $M\ge N^a$ and every target distribution, some quantum algorithm with unrestricted space makes between $X/C$ and $CX$ queries, where $X=N^{2/(2\ell+1)}N_0^{1/(2\ell+1)}$, and succeeds with probability at least $p$.
--
--   Differences from the source:
--   - correction: no lower bound on M (Definition 6.1: M a polynomial of N) → M ≥ N^a for an existential exponent a ("M a sufficiently large polynomial of N"); reason: without it the claim is false: for M = ℓ there is a single valid tuple and no pair of different valid tuples, so no algorithm succeeds; the algorithm of the proof queries Θ(K^{1/ℓ}N^{1/ℓ}) distinct points of [M]
--   - encoding: "uses Θ(X) queries", "constant probability" → ∃ p > 0, C ≥ 1: for every target the query count lies in [X/C, C·X] and the success probability is ≥ p; reason: Θ is both an upper and a lower bound on the query count (BRIEF pitfall); asymptotic convention
--   - encoding: a quantum algorithm (space unrestricted) → a QAlg with an arbitrary finite register (no bound on |Q|); reason: the theorem places no space bound
--   - encoding: the target y ← 𝒟 is given to the algorithm → the program may depend on y (`prog : [N] → List …`), success averaged over y ~ 𝒟 and uniform H, G; reason: this is how an input is given to a query algorithm; same instances
--   - encoding: N = 2^n, N₀ = 2^{n₀} for the quantum oracles (pp. 14, 53) → H : Fin M → Fin (2^n), G : (Fin ℓ → Fin M) → Fin (2^{n₀}), xor and ⟨·,·⟩ through BitVec; reason: the paper's convention; same instances
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Theorem 6.5, p. 27

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Theorem 6.5** (arXiv:2602.23763v3, p. 27). For any `ℓ ≥ 2`, there exists a quantum algorithm
that uses `Θ(N^{2/(2ℓ+1)} N₀^{1/(2ℓ+1)})` queries and solves `ℓ`-Nested Collision Finding with
constant probability if `N₀ = Ω(N^{1/ℓ})` and `N₀ = O(N^{3/(ℓ-1)})`.

Reading: for all constants `c₁, c₂ > 0` (`c₁ N^{1/ℓ} ≤ N₀ ≤ c₂ N^{3/(ℓ-1)}`) there are a success
probability `p > 0`, a constant `C ≥ 1`, an exponent `a` and a threshold `N_*` such that for every
`N = 2^n ≥ N_*`, `N₀ = 2^{n₀}` in the window, every `M ≥ N^a` and every target distribution some
quantum algorithm (space unrestricted) makes between `X/C` and `C X` queries,
`X = N^{2/(2ℓ+1)} N₀^{1/(2ℓ+1)}`, and succeeds with probability at least `p`. The lower bound
`M ≥ N^a` ("`M` a sufficiently large polynomial of `N`") is added: the algorithm queries more than
`N^{1/ℓ}` distinct points of `[M]`, and for small `M` (e.g. `M = ℓ`, a single valid tuple) no
algorithm succeeds. -/
theorem theorem_6_5 (l : ℕ) (hl : 2 ≤ l) (c1 c2 : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2) :
    ∃ p : ℝ, 0 < p ∧ ∃ C : ℝ, 1 ≤ C ∧ ∃ a : ℝ, ∃ Nstar : ℕ, ∀ n n0 M : ℕ, Nstar ≤ 2 ^ n →
      ((2 : ℝ) ^ n) ^ a ≤ M →
      c1 * ((2 : ℝ) ^ n) ^ ((1 : ℝ) / l) ≤ (2 : ℝ) ^ n0 →
      (2 : ℝ) ^ n0 ≤ c2 * ((2 : ℝ) ^ n) ^ ((3 : ℝ) / ((l : ℝ) - 1)) →
      ∀ D : Fin (2 ^ n) → ℝ, IsDistribution D →
      ∃ A : QAlg M l n n0,
        A.QueriesBetween
          (C⁻¹ * (((2 : ℝ) ^ n) ^ ((2 : ℝ) / (2 * l + 1)) *
            ((2 : ℝ) ^ n0) ^ ((1 : ℝ) / (2 * l + 1))))
          (C * (((2 : ℝ) ^ n) ^ ((2 : ℝ) / (2 * l + 1)) *
            ((2 : ℝ) ^ n0) ^ ((1 : ℝ) / (2 * l + 1)))) ∧
        p ≤ A.success D := by sorry

end NestedCollisionTS
