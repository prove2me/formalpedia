-- Prove2me | Theorems.hex_1a.hex_6e.Thm_MatDiffQ_claim_23
-- name    : MatDiffQ.claim_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:00.39549+00:00
-- url     : https://prove2.me/theorems/1a6e48c2-be91-5874-a4db-36f3057cdc53
-- title:
--   Claim 23 — decision QPE lower bound Ω((1/δ)|log(1−p)|)
-- statement:
--   There is a universal $c_0>0$ such that for all $n$, $0<\delta\le\pi/16$ and $p\in(3/4,1)$: every oracle circuit with Boolean output and access to one oracle on $n$ qubits that outputs `true` with probability at least $p$ when the oracle is $U_\delta$ and `false` with probability at least $p$ when it is $U_\theta$ for any $\theta\in(2\delta,\pi-2\delta]$, where $U_\theta=\exp(i\theta|0\rangle\langle0|)$, makes at least $c_0\frac1\delta|\log(1-p)|$ uses of $U$ and $U^{-1}$ (controlled uses included).
--
--   Differences from the source:
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: a diagonal unitary on C^N → on n qubits, N = 2ⁿ; reason: the paper's N = 2ⁿ
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Claim 23, p. 51

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit

open scoped Matrix

namespace MatDiffQ

/-- **Claim 23** (Query lower bound on decision QPE; arXiv:2605.16195v1, p. 51). There is a
universal constant `c₀ > 0` such that: let `U = exp(iθ|0⟩⟨0|)` be the diagonal unitary on
`n` qubits (`N = 2ⁿ`), where either (i) `θ = δ` or (ii) `θ ∈ (2δ, π − 2δ]`, for a given
`0 < δ ≤ π/16`. For success probability `p ∈ (3/4, 1)`, every quantum algorithm (an oracle
circuit chosen from `n, δ, p`, with output `true` for case (i)) that decides the case with
probability at least `p` for every such `θ` makes at least `c₀ (1/δ) |log(1 − p)|` uses of `U`
and `U⁻¹` (controlled uses included). -/
theorem claim_23 :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (n : ℕ) (δ p : ℝ), 0 < δ → δ ≤ Real.pi / 16 → 3 / 4 < p → p < 1 →
        ∀ circ : OracleCircuit Unit (fun _ => n) Bool,
          p ≤ circ.prob (fun _ => Utheta (zeroBits n) δ) (· = true) →
          (∀ θ : ℝ, 2 * δ < θ → θ ≤ Real.pi - 2 * δ →
            p ≤ circ.prob (fun _ => Utheta (zeroBits n) θ) (· = false)) →
          c₀ * (1 / δ) * |Real.log (1 - p)| ≤ queries circ.gates () := by sorry

end MatDiffQ
