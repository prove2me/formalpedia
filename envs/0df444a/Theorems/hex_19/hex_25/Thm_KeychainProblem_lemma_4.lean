-- Prove2me | Theorems.hex_19.hex_25.Thm_KeychainProblem_lemma_4
-- name    : KeychainProblem.lemma_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:56:00.958603+00:00
-- url     : https://prove2.me/theorems/19256a0a-0c05-5d5e-898f-a581e7683b46
-- title:
--   Lemma 4 — reward (n + 1)/2 is achievable iff the adjacency matrix is permute-equivalent to a full upper triangle
-- statement:
--   Consider a Keychain Order Selection instance with $n$ keys and $n$ keychains and adjacency matrix $A$ ($A_{i,j}=1$ iff key $i$ is on keychain $j$). Under the uniform prior, some policy achieves reward exactly $(n+1)/2$ if and only if $A$ is permute-equivalent to a matrix $B$ with a full upper triangle. Here $B_{i,j}=A_{\rho(i),\gamma(j)}$ for permutations $\rho,\gamma$, and $B_{i,j}=1$ for all $i\le j$.
--
--   Differences from the source:
--   - encoding: p ∈ Δ[n] uniform, keychains C_i ∈ 2^[n] \ {∅} (Section 4) → 0 < n and every keychain nonempty; reason: the uniform prior on [n] exists only for n ≥ 1; nonempty keychains are the standing assumption of Section 4
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Lemma 4, p. 42

import Mathlib
import Definitions.hex_26.hex_3e.Def_KeychainProblem_OrderSelection

namespace KeychainProblem

/-- **Lemma 4** (Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem,
arXiv:2509.06187v2, Lemma 4, p. 42). Consider an instance of the Keychain Order Selection
problem with an equal number `n` of keys and keychains, and let `A` be its adjacency matrix
(`A_{i,j} = 1` iff key `i` is on keychain `j`). With the uniform prior, the locksmith can achieve
reward `(n + 1)/2` (some valid policy has expected reward `(n + 1)/2`) if and only if `A` is
permute-equivalent to some `B` with a full upper triangle (`B_{i,j} = A_{ρ(i), γ(j)}` for
permutations `ρ, γ`, and `B_{i,j} = 1` for all `i ≤ j`).

**Formalization Note.** Keys and keychains `Fin n`, `n ≥ 1`, nonempty keychains (Section 4);
policies adaptive and possibly randomized. -/
theorem lemma_4 (n : ℕ) (hn : 0 < n) (C : Fin n → Finset (Fin n))
    (hC : ∀ j, (C j).Nonempty) :
    (∃ π : OPolicy n n, π.Valid C ∧ kosReward (uniformPrior n) π = ((n : ℝ) + 1) / 2) ↔
      PermEquivFullUpper (adjMatrix C) := by sorry

end KeychainProblem
