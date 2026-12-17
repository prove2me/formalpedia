-- Prove2me | Theorems.hex_04.hex_a5.Thm_KeychainProblem_proposition_5
-- name    : KeychainProblem.proposition_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:55:21.930646+00:00
-- url     : https://prove2.me/theorems/04a5b20e-d80d-58cd-b0e3-23cf118ac420
-- title:
--   Proposition 5 — a polynomial-time 1/2-approximation for Keychain Order Selection
-- statement:
--   There is a $(1/2)$-approximation of the Bayes optimal strategy for Keychain Order Selection. A polynomial-time algorithm outputs, on every instance, a non-adaptive policy (an order of the keychains and a partial key selection). Its expected reward is at least half the Bayes optimal reward over all adaptive, possibly randomized policies.
--
--   Differences from the source:
--   - reading: there is a (1/2)-approximation → there is a polynomial-time algorithm achieving it; reason: the paper's algorithm (pp. 18, 44) is polynomial (best of an order and its reverse, each solved by Proposition 1); without a time bound the Bayes optimal policy is a 1-approximation and the claim would be empty
--   - encoding: policy (κ, σ) with σ : C → [m] a bijection and κ an injective key selection, keys never played earning nothing (footnote 9) → an order ord (round r plays keychain ord r, σ = ord⁻¹) and a partial selection κ : keychains → keys ∪ {none}, executed by orderExec; reason: κ may be partial when m > n (footnote 9)
--   - encoding: prior p ∈ Δ[n] real → rational prior, n and m in unary; reason: algorithm inputs are finite strings
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Proposition 5, p. 18

import Mathlib
import Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity
import Definitions.hex_26.hex_3e.Def_KeychainProblem_OrderSelection

namespace KeychainProblem

/-- **Proposition 5** (Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem,
arXiv:2509.06187v2, Proposition 5, p. 18; restated with proof on p. 44). There is a
`(1/2)`-approximation of the Bayes optimal strategy for the Keychain Order Selection problem: a
polynomial-time algorithm that on every instance outputs a non-adaptive policy `(κ, σ)` (an
order of the keychains and a partial key selection) whose expected reward is at least half of
the Bayes optimal reward over all adaptive, possibly randomized policies.

**Formalization Note.** Polynomial time is part of the claim (the paper's algorithm, best of an
order and its reverse each solved by Proposition 1; without a time bound the Bayes optimal
policy itself would be a 1-approximation). Bit-model polynomial time on instance codes (`n`, `m`
in unary, rational prior); keychains nonempty; the key selection may be partial (`m` may exceed
`n`, footnote 9). The output is executed by `orderExec`. -/
theorem proposition_5 :
    ∃ A : List Bool → List Bool, PolyTime A ∧
      ∀ I : KOSInstQ, I.Valid →
        ∃ (ord : Equiv.Perm (Fin I.m)) (κ : Fin I.m → Option (Fin I.n)),
          A I.code.enc = (orderPolicyCode ord κ).enc ∧
            (1 / 2 : ℝ) * kosOPT I.C I.prior ≤ kosReward I.prior (orderExec I.C ord κ) := by sorry

end KeychainProblem
