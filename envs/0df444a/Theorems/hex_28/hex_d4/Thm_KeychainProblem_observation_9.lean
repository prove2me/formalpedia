-- Prove2me | Theorems.hex_28.hex_d4.Thm_KeychainProblem_observation_9
-- name    : KeychainProblem.observation_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:55:09.664329+00:00
-- url     : https://prove2.me/theorems/28d44a48-fecf-5d6c-859b-5824a729ea00
-- title:
--   Observation 9 — KOS with n keys, n keychains and uniform prior: reward at most (n + 1)/2
-- statement:
--   In any Keychain Order Selection instance with equally many keys and keychains ($n$ each) and the uniform prior, every valid (adaptive, possibly randomized) policy has expected reward at most $(n+1)/2$.
--
--   Differences from the source:
--   - encoding: p ∈ Δ[n] uniform, keychains C_i ∈ 2^[n] \ {∅} (Section 4) → 0 < n and every keychain nonempty; reason: the uniform prior on [n] exists only for n ≥ 1; nonempty keychains are the standing assumption of Section 4
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Observation 9, p. 42

import Mathlib
import Definitions.hex_26.hex_3e.Def_KeychainProblem_OrderSelection

namespace KeychainProblem

/-- **Observation 9** (Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem,
arXiv:2509.06187v2, Observation 9, p. 42). Consider any instance of the Keychain Order Selection
problem with an equal number `n` of keys and keychains. When `p` is the uniform distribution, the
locksmith's reward is at most `(n + 1)/2`: every valid (adaptive, possibly randomized) policy has
expected reward at most `(n + 1)/2`.

**Formalization Note.** Keys and keychains `Fin n`; keychains nonempty and `n ≥ 1` (Section 4:
`C_i ∈ 2^[n] \ {∅}`, `p ∈ Δ[n]`, which needs a key); uniform prior `1/n`. -/
theorem observation_9 (n : ℕ) (hn : 0 < n) (C : Fin n → Finset (Fin n))
    (hC : ∀ j, (C j).Nonempty) (π : OPolicy n n) (hπ : π.Valid C) :
    kosReward (uniformPrior n) π ≤ ((n : ℝ) + 1) / 2 := by sorry

end KeychainProblem
