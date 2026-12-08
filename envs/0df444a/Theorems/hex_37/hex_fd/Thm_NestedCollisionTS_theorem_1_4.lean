-- Prove2me | Theorems.hex_37.hex_fd.Thm_NestedCollisionTS_theorem_1_4
-- name    : NestedCollisionTS.theorem_1_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:17:14.323479+00:00
-- url     : https://prove2.me/theorems/37fd5eaa-8da2-5f44-996d-d65072a991cc
-- title:
--   Theorem 1.4 — classical separation instance: 2-Nested Collision Finding with G : [M]² → [N²] needs S^{3/4} T = Ω(N^{5/4})
-- statement:
--   **Theorem 1.4** (arXiv:2602.23763v3, p. 5; separation between space-bounded and unbounded classical computation). Every classical algorithm that solves 2-Nested Collision Finding with oracles $H:[M]\to[N]$ and $G:[M]^2\to[N^2]$, using space $S$ and $T$ queries, satisfies $S^{3/4}T=\Omega(N^{5/4})$, provided $S=\Omega(\log N)$ and $S=O(N^{1/3})$.
--
--   Lean: the constants are read as in Theorem 10.1, with $M\le N^{c_M}$ and every target distribution.
--
--   Differences from the source:
--   - encoding: "constant probability", "S = Ω(log N)", "S = O(N^a)", "M, N₀ polynomials of N" and the Ω of the conclusion → p, c_lo, c_hi, c_M, c_0 universally quantified first; the Ω constant c > 0 and a threshold N_* existential after them, independent of N, M, N₀, S, T, the target and the algorithm; reason: standing asymptotic convention of the plan (BRIEF standing assumption 1); same instances
--   - reading: classical algorithm with space S (the paper does not define the model) → at most 2^S states between steps, randomized computationally unbounded transitions, each query reads its address from the state and stores the answer in the state; output decoded from the final state; reason: standard branching-program model (BRIEF standing assumption 5)
--   - reading: G : [M²] → [N²] → G : [M]² → [N²]; reason: Definition 6.1 has G : [M]^ℓ → [N₀]; [M^ℓ] is read as [M]^ℓ (notation, BRIEF pitfall)
--   - reading: the introduction's informal problem (two distinct ordered ℓ-tuples in [M]^ℓ of H-sum 0, p. 4) → the formal ℓ-Nested Collision Finding of Definition 6.1 (two different valid tuples x₁ < ⋯ < x_ℓ, H-sum y, y ← 𝒟 given to the algorithm), for every target distribution 𝒟; reason: the introduction says the problem may be strengthened to any fixed or random y and defines it with sum 0 only "for simplicity"; Section 6 (p. 26) formalizes the problem as Definition 6.1, and Theorems 10.1/10.3, of which these are instances, are stated and proved for it
--   - encoding: the target y ← 𝒟 is given to the algorithm → the program may depend on y (`prog : [N] → List …`), success averaged over y ~ 𝒟 and uniform H, G; reason: this is how an input is given to a query algorithm; same instances
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Theorem 1.4, p. 5

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_70.hex_c3.Def_NestedCollisionTS_Models

set_option autoImplicit false

open NestedCollisionTS

namespace NestedCollisionTS

/-- **Theorem 1.4** (arXiv:2602.23763v3, p. 5; separation between space-bounded and unbounded
classical computation). Any classical algorithm that solves 2-Nested Collision Finding with oracles
`H : [M] → [N]` and `G : [M]^2 → [N^2]`, with space `S` and `T` oracle queries, must satisfy
`S^{3/4} T = Ω(N^{5/4})` if `S = Ω(log N)` and `S = O(N^{1/3})`.

Constants read as in Theorem 10.1; `M ≤ N^{c_M}`; every target distribution. (The printed
`G : [M^2] → [N^2]` is read as `[M]^2 → [N^2]`.) -/
theorem theorem_1_4 (p cM clo chi : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hcM : 0 < cM)
    (hclo : 0 < clo) (hchi : 0 < chi) :
    ∃ c : ℝ, 0 < c ∧ ∃ Nstar : ℕ, ∀ (N M : ℕ) [NeZero N], Nstar ≤ N →
      (M : ℝ) ≤ (N : ℝ) ^ cM →
      ∀ D : Fin N → ℝ, IsDistribution D →
      ∀ S T : ℕ, clo * Real.log N ≤ S → (S : ℝ) ≤ chi * (N : ℝ) ^ ((1 : ℝ) / 3) →
      ∀ A : CAlg M N 2 (N ^ 2), A.SpaceAtMost S → A.QueriesAtMost T → p ≤ A.success D →
        c * (N : ℝ) ^ ((5 : ℝ) / 4) ≤ (S : ℝ) ^ ((3 : ℝ) / 4) * T := by sorry

end NestedCollisionTS
