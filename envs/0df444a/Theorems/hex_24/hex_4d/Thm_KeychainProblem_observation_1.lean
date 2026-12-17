-- Prove2me | Theorems.hex_24.hex_4d.Thm_KeychainProblem_observation_1
-- name    : KeychainProblem.observation_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:56:31.32113+00:00
-- url     : https://prove2.me/theorems/244d5270-f723-504d-aa2f-63618aa303c5
-- title:
--   Observation 1 — one correct key: a Bayes optimal policy is deterministic and exploitative
-- statement:
--   For the Keychain Problem with one correct key there is a Bayes optimal policy that is deterministic and exploitative. Precisely: for every keychain sequence $C_1,\dots,C_m\subseteq[n]$ and every prior $p\in\Delta([n])$, some valid, deterministic, exploitative policy has expected reward at least that of every valid (history-dependent, possibly randomized) policy.
--
--   Differences from the source:
--   - encoding: policies possibly randomized → behavioural policies (a distribution per history); reason: the standard representation; with perfect recall it has the same expected rewards as mixtures of deterministic policies
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Observation 1, p. 7

import Mathlib
import Definitions.hex_12.hex_aa.Def_KeychainProblem_Policies
import Definitions.hex_2c.hex_da.Def_KeychainProblem_Basic

namespace KeychainProblem

/-- **Observation 1** (Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem,
arXiv:2509.06187v2, Observation 1, p. 7). For the Keychain Problem with one correct key (known
keychain order `C_1, …, C_m ⊆ [n]`, prior `p ∈ Δ([n])` of the correct key), there is a Bayes
optimal policy that is deterministic and exploitative: a valid, deterministic, exploitative
policy whose expected reward is at least that of every valid (history-dependent, possibly
randomized) policy.

**Formalization Note.** Keys `Fin n`, `⊥ = none`; policies are behavioural (`KPolicy`);
exploitative is Definition 1 with the identified keys of the history; the keychains are any
finite list of subsets of `Fin n` and `p` any probability vector. -/
theorem observation_1 (n : ℕ) (C : List (Finset (Fin n))) (p : Fin n → ℝ) (hp : IsProbVec p) :
    ∃ π : KPolicy n, π.Valid ∧ π.Deterministic ∧ π.Exploitative ∧
      ∀ π' : KPolicy n, π'.Valid → basicReward C p π' ≤ basicReward C p π := by sorry

end KeychainProblem
