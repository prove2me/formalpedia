-- Prove2me | Theorems.hex_2c.hex_a6.Thm_MatDiffQ_lemma_25
-- name    : MatDiffQ.lemma_25
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:33.445233+00:00
-- url     : https://prove2.me/theorems/2ca638f5-6498-54fb-897e-434924ed256d
-- title:
--   Lemma 25 — entry-estimation lower bound Ω((L_θ²/ϵ_δ)|log(1−p)|) on the QPE instances
-- statement:
--   There is a universal $c_0>0$ such that for all $n$, $\mathrm{nanc}\ge1$, $0<\delta\le\pi/16$, $t>0$ and $p\in(3/4,1)$: with $A_\theta$, $L_\theta$, $\epsilon_\delta$ as in Lemma 24, every oracle circuit (chosen from $n,\mathrm{nanc},\delta,t,p$) that, for every $\theta\in\{\delta\}\cup(2\delta,\pi-2\delta)$ and every exact block-encoding $U$ of $A_\theta$ (constant 1, nanc ancillas), outputs $z$ with $|z-\langle0|X_\theta(t)|0\rangle|\le\epsilon_\delta$ with probability at least $p$, makes at least $c_0\frac{L_\theta^2}{\epsilon_\delta}|\log(1-p)|$ uses of the block-encoding, for every such $\theta$.
--
--   Differences from the source:
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: 'requires Ω((L_θ²/ϵ_δ)|log(1−p)|) uses' with θ-dependent L_θ → the bound for every θ of the class, for every circuit correct on the whole class; reason: R14
--   - encoding: a block-encoding for A (ancilla count unstated) → nanc ≥ 1 ancilla qubits; reason: the LCU (E33) needs one ancilla; with nanc = 0 A_θ has no exact block-encoding except at θ = π/2
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Lemma 25, p. 53

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit

open scoped Matrix

namespace MatDiffQ

/-- **Lemma 25** (arXiv:2605.16195v1, p. 53). There is a universal constant `c₀ > 0` such that:
consider the instances `A_θ = −sin θ |0⟩⟨0| − ∑_{n≠0} |n⟩⟨n|` on `n` qubits with either (i)
`θ = δ` or (ii) `θ ∈ (2δ, π − 2δ)`, for a given `0 < δ ≤ π/16`; let `t > 0`,
`L_θ = ∫₀ᵗ ds ‖e^{sA_θ}‖`, `ϵ_δ = 3 L_δ² sin δ / 100` and `X_θ(t)` the solution (2) with `C = 1`,
`B = D = 0`. For `p ∈ (3/4, 1)`, every quantum algorithm (an oracle circuit chosen from
`n, nanc, δ, t, p`) that, for every such `θ` and every block-encoding `U_A` of `A_θ`
(normalization `1`, `nanc ≥ 1` ancillas), computes `⟨0|X_θ(t)|0⟩` within error `ϵ_δ` with
probability at least `p` makes at least `c₀ (L_θ²/ϵ_δ) |log(1 − p)|` uses of the
block-encoding (forward, inverse or controlled), for every such `θ`. -/
theorem lemma_25 :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ (n nanc : ℕ) (δ t p : ℝ), 1 ≤ nanc → 0 < δ → δ ≤ Real.pi / 16 → 0 < t →
        3 / 4 < p → p < 1 →
        let L : ℝ → ℝ := fun θ =>
          ∫ s in (0 : ℝ)..t, specNorm (expT s (Atheta (zeroBits n) θ))
        let εδ : ℝ := 3 * L δ ^ 2 * Real.sin δ / 100
        ∀ circ : OracleCircuit Unit (fun _ => n + nanc) ℂ,
          (∀ θ : ℝ, (θ = δ ∨ (2 * δ < θ ∧ θ < Real.pi - 2 * δ)) →
            ∀ U : Op (n + nanc), IsBlockEncoding 1 0 U (Atheta (zeroBits n) θ) →
              p ≤ circ.prob (fun _ => U) (fun z =>
                ‖z - braket (ket0 n) (solX (Atheta (zeroBits n) θ) 0 1 0 t) (ket0 n)‖ ≤ εδ)) →
          ∀ θ : ℝ, (θ = δ ∨ (2 * δ < θ ∧ θ < Real.pi - 2 * δ)) →
            c₀ * (L θ ^ 2 / εδ) * |Real.log (1 - p)| ≤ queries circ.gates () := by sorry

end MatDiffQ
