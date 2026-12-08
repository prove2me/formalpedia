-- Prove2me | Theorems.hex_17.hex_a3.Thm_MatDiffQ_theorem_21
-- name    : MatDiffQ.theorem_21
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:19.355479+00:00
-- url     : https://prove2.me/theorems/17a38cd1-4278-5439-ac0c-23fa883057ac
-- title:
--   Theorem 21 — time-dependent linear-systems approach (corrected: µL̃₁ ↦ max{1, µL̃₁})
-- statement:
--   There are universal $C_0,\kappa$ such that for all $n,\mathrm{nanc}$, $t\ge0$, $\epsilon>0$, $a,b,c,d>0$, known $\tilde L_1,\tilde L_2>0$ and $\Gamma\ge0$, with $\mu=\max\{a,b\}$, $g=c\tilde L_2/\epsilon$, $\Lambda$ over $\{t,a,b,c,d,\epsilon,\tilde L_1,\tilde L_2,\Gamma,2^n,2^{\mathrm{nanc}}\}$ and $\Lambda_q$ over $\{t,a,b,c,d,\epsilon,\tilde L_1,\tilde L_2\}$, there are a time grid $J=2^r$ and an oracle circuit that, for every $C^1$ instance accessed through (B2)-(B5) with $\max_s\{t\|A'(s)\|,t\|B'(s)\|,\|C'(s)\|/c\}\le\Gamma$, $\tilde L_1\ge\|W_Y\|_{L1}+\frac dc\max_{s\le s'}\|W_Y(s',s)\|$ ($Y=A,B$) and $\tilde L_2\ge\sqrt{(\int_0^t\|W_A(t,s)\phi\|^2ds+\frac dc\|W_A(t,0)\phi\|^2)(\int_0^t\|W_B(t,s)\psi\|^2ds+\frac dc\|W_B(t,0)\psi\|^2)}$, estimates $\langle\phi|X(t)|\psi\rangle$ (B102) within $\epsilon$ with probability at least $2/3$, using at most $C_0g\max\{1,\mu\tilde L_1\}\ell(g)$ queries to each of $U_\phi,U_\psi$, at most $C_0g\max\{1,\mu\tilde L_1\}\ell(g)\ell(t\mu c^2\tilde L_1\tilde L_2/(d\epsilon))$ to each of $U_A,U_B$, at most $C_0\max\{1,g\}$ to each of $U_C,U_D$, at most $C_0g\max\{1,\mu\tilde L_1\}\ell(t\mu)\ell(\Gamma/\mu)\Lambda^\kappa(1+\mathrm{nanc})$ additional gates and at most $C_0g\max\{1,\mu\tilde L_1\}\ell(t\mu)\Lambda_q^\kappa$ queries in total.
--
--   Differences from the source:
--   - correction: µL̃₁ (can fall below 1) → max{1, µL̃₁}; reason: P2: at t = 0 the printed bound allows fewer than one query/gate, but estimating ⟨ϕ|D|ψ⟩ to ϵ < d needs Ω(d/ϵ) queries; identical for values ≥ 1, the paper's regime (M = ⌈tµ⌉ > 1)
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: log x, log log x → ℓ(x) = max{1, ln x} and ℓ(ℓ(x)); reason: R2: logarithms in complexity bounds are bounded below by 1
--   - reading: O(cL̃₂/ϵ) → C₀ · max{1, cL̃₂/ϵ}; reason: R13: O-notation is about large values; one query is unavoidable when the bound falls below 1
--   - reading: Õ(g) / 'polylogarithmic factors' → ≤ C₀ · g · Λ^κ with universal C₀, κ and Λ_q (queries) = ∑ₓ (ℓ(x) + ℓ(1/x)) over t, a, b, c, d, ϵ, L̃₁, L̃₂ and Λ (gates) over t, a, b, c, d, ϵ, L̃₁, L̃₂, Γ, 2ⁿ, 2^{nanc}; reason: R3: the hidden factors are polylogarithmic in the statement's parameters; the query bound carries no N or nanc dependence (p. 1: only the gate complexities contain poly(n) factors; Theorems 12-13 count queries independently of n), while the gate bound may carry poly(n, nanc)
--   - reading: L̃₁, L̃₂ (defined with ':=' from W_A, W_B) and the derivative maximum of the hidden matrices in the bound → a known upper bound passed to the circuit, assumed for every instance; reason: R12: the circuit is chosen before A; the paper does the same for ξ_Y and L̃; exact when the bound is attained
--   - reading: gate counts that ignore the number of block-encoding ancilla qubits ('we will ignore the dependence on a', p. 17) → the gate bound carries a factor (1 + nanc); reason: R8b: the dropped ancilla dependence is at most linear (reflections on the ancilla register)
--   - reading: a time register of J grid points, J polynomial in t, 1/ϵ and the derivative bound → J = 2^r with r chosen by the circuit (existential before the instance), τ_j = j t / J; reason: R9: the grid is part of the algorithm
--   - reading: a ≥ ‖A(t)‖ (> 0) for time-dependent A → ‖A(s)‖ ≤ a for every s ∈ [0,t], with a > 0; reason: R10: the bound is uniform on [0,t]
--   - encoding: A′(s) appears in the bounds (A differentiable on [0,t]) → A is C¹ on [0,t] (entrywise), with derivative bound Γ (`TDCoeff`); reason: the standing assumption of Appendix B, p. 29
--   - encoding: W_A(t,s) = T̃ e^{∫_s^t A} (anti-time-ordered exponential, (B6), (B8)) → any family W with W(s,s) = 1 and ∂_t W(t,s) = W(t,s) A(t) on [0,T]² (`IsTransition`); reason: the ODE (B6) has exactly one solution for continuous A; quantifying over it is the same object
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
--   - encoding: U_D a block-encoding of D(τ)/d → U_D an exact block-encoding of 1 ⊗ D/d (constant D); reason: (B5), p. 29
--   - encoding: block-encodings using at most a ≥ 0 ancilla qubits → block-encodings with exactly nanc ancilla qubits, for every nanc ≥ 0; reason: every count is covered by its own nanc; the bounds are monotone in nanc
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Theorem 21, p. 41

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit
import Definitions.hex_b3.hex_48.Def_MatDiffQ_TimeDep

open scoped Matrix

namespace MatDiffQ

/-- **Theorem 21** (Cost of estimating a matrix entry in the time-dependent setting (linear
systems approach); arXiv:2605.16195v1, p. 41), **corrected: `µL̃₁` read as `max{1, µL̃₁}`**.
There are universal constants `C₀, κ` such that: for `t ≥ 0`, `ϵ > 0`, `a, b, c, d > 0`, known
`L̃₁, L̃₂ > 0` and a known `Γ ≥ max_{s∈[0,t]} {t‖A′(s)‖, t‖B′(s)‖, ‖C′(s)‖/c}`, with
`µ = max{a, b}`, there is an oracle circuit, with a time grid `J = 2^r` of its choice, that for
every `C¹` instance (`max_s ‖A(s)‖ ≤ a`, `max_s ‖B(s)‖ ≤ b`, `max_s ‖C(s)‖ ≤ c`, constant `D`)
accessed through (B2)-(B5) with
`L̃₁ ≥ max_{Y∈{A,B}} (‖W_Y‖_{L1} + (d/c) max_{s≤s′} ‖W_Y(s′,s)‖)` and
`L̃₂ ≥ √((∫₀ᵗ ds ‖W_A(t,s)ϕ‖² + (d/c)‖W_A(t,0)ϕ‖²)(∫₀ᵗ ds ‖W_B(t,s)ψ‖² + (d/c)‖W_B(t,0)ψ‖²))`,
estimates `⟨ϕ|X(t)|ψ⟩ = ⟨ϕ|W_A(t,0)† D W_B(t,0)|ψ⟩ + ∫₀ᵗ ds ⟨ϕ|W_A(t,s)† C(s) W_B(t,s)|ψ⟩` within
additive error `ϵ` with probability at least `2/3`, using `O(cL̃₂/ϵ × µL̃₁ × log(cL̃₂/ϵ))` queries
to `U_ϕ, U_ψ` and inverses (each), `O(cL̃₂/ϵ × µL̃₁ × log(cL̃₂/ϵ) × log(tµc²L̃₁L̃₂/(dϵ)))` to
`U_A, U_B` (each), `O(cL̃₂/ϵ)` to `U_C, U_D` and inverses (each),
`Õ(cL̃₂/ϵ × µL̃₁ × log(tµ) × log(Γ/µ))` additional gates and
`Õ((µc/ϵ) L̃₁ L̃₂ log(tµ))` queries overall (`log = ℓ`; `O(cL̃₂/ϵ)` as `C₀ max{1, cL̃₂/ϵ}`; `Õ` as
`Λ^κ` over `t, a, b, c, d, ϵ, L̃₁, L̃₂, Γ, 2ⁿ, 2^{nanc}` for the gates and `Λ_q^κ` over
`t, a, b, c, d, ϵ, L̃₁, L̃₂` for the overall query count; gate count with the factor `1 + nanc`). -/
theorem theorem_21 :
    ∃ C₀ κ : ℝ, 0 < C₀ ∧ 0 < κ ∧
      ∀ (n nanc : ℕ) (t ε a b c d L1 L2 Γ : ℝ),
        0 ≤ t → 0 < ε → 0 < a → 0 < b → 0 < c → 0 < d → 0 < L1 → 0 < L2 → 0 ≤ Γ →
        let μ := max a b
        let g := c * L2 / ε
        let Λq := polyLogArg [t, a, b, c, d, ε, L1, L2]
        let Λ := polyLogArg [t, a, b, c, d, ε, L1, L2, Γ, (2 : ℝ) ^ n, (2 : ℝ) ^ nanc]
        ∃ (r : ℕ) (circ : OracleCircuit Orc (widthT n r nanc) ℂ),
          (∀ j ∈ [Orc.phi, Orc.psi],
            (queries circ.gates j : ℝ) ≤ C₀ * g * max 1 (μ * L1) * ell g) ∧
          (∀ j ∈ [Orc.A, Orc.B],
            (queries circ.gates j : ℝ) ≤
              C₀ * g * max 1 (μ * L1) * ell g * ell (t * μ * c ^ 2 * L1 * L2 / (d * ε))) ∧
          (∀ j ∈ [Orc.C, Orc.D], (queries circ.gates j : ℝ) ≤ C₀ * max 1 g) ∧
          (gateCount circ.gates : ℝ) ≤
            C₀ * g * max 1 (μ * L1) * ell (t * μ) * ell (Γ / μ) * Λ ^ κ * (1 + nanc) ∧
          (totalQueries circ.gates : ℝ) ≤ C₀ * g * max 1 (μ * L1) * ell (t * μ) * Λq ^ κ ∧
          ∀ (A B C : ℝ → Op n) (D : Op n) (WA WB : ℝ → ℝ → Op n) (ϕ ψ : Bits n → ℂ)
            (O : ∀ j, Op (widthT n r nanc j)) (ΓA ΓB ΓC : ℝ),
            TDCoeff A t a ΓA → TDCoeff B t b ΓB → TDCoeff C t c ΓC →
            t * ΓA ≤ Γ → t * ΓB ≤ Γ → ΓC / c ≤ Γ →
            IsTransition A t WA → IsTransition B t WB →
            AccessT n r nanc t a b c d A B C D ϕ ψ O →
            (∃ lA wA, L1NormLE WA t lA ∧
              (∀ s ∈ Set.Icc 0 t, ∀ s' ∈ Set.Icc 0 t, s ≤ s' → specNorm (WA s' s) ≤ wA) ∧
              lA + d / c * wA ≤ L1) →
            (∃ lB wB, L1NormLE WB t lB ∧
              (∀ s ∈ Set.Icc 0 t, ∀ s' ∈ Set.Icc 0 t, s ≤ s' → specNorm (WB s' s) ≤ wB) ∧
              lB + d / c * wB ≤ L1) →
            Real.sqrt (((∫ s in (0 : ℝ)..t, vnorm (WA t s *ᵥ ϕ) ^ 2) +
                d / c * vnorm (WA t 0 *ᵥ ϕ) ^ 2) *
              ((∫ s in (0 : ℝ)..t, vnorm (WB t s *ᵥ ψ) ^ 2) +
                d / c * vnorm (WB t 0 *ᵥ ψ) ^ 2)) ≤ L2 →
            2 / 3 ≤ circ.prob O (fun z => ‖z - braket ϕ (solXT C D WA WB t) ψ‖ ≤ ε) := by sorry

end MatDiffQ
