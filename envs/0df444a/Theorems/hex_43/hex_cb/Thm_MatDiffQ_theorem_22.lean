-- Prove2me | Theorems.hex_43.hex_cb.Thm_MatDiffQ_theorem_22
-- name    : MatDiffQ.theorem_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:31.644487+00:00
-- url     : https://prove2.me/theorems/43cbfd01-1933-587e-a804-1bd642479b3d
-- title:
--   Theorem 22 — time-dependent LCHS approach (corrected: gate factor max{1, tµ + µd/c})
-- statement:
--   There are universal constants $C_0,\kappa>0$ such that for all $n,\mathrm{nanc}$, $t\ge0$, $\epsilon>0$, $a,b,c,d>0$, integrable known functions $\xi_A,\xi_B$ on $[0,t]$ and known bounds $\Gamma\ge\max_s\{\|A'(s)\|,\|B'(s)\|\}$, $\Gamma_C\ge\max_s\|C'(s)\|$, with $\mu=\max\{a,b\}$, $L_2=\sqrt{(\frac dce^{2\int_0^t\xi_A}+\int_0^tds\,e^{2\int_s^t\xi_A})(\frac dce^{2\int_0^t\xi_B}+\int_0^tds\,e^{2\int_s^t\xi_B})}$, $g=cL_2/\epsilon$ and $g_t=\max\{t/a,t/b,t^2\}$, there are a time grid $J=2^r$ and an oracle circuit such that for every $C^1$ instance ($\|A(s)\|\le a$, $\|B(s)\|\le b$, $\|C(s)\|\le c$, $\|A'(s)\|,\|B'(s)\|\le\Gamma$ and $\|C'(s)\|\le\Gamma_C$ on $[0,t]$, constant $D$, $\mathrm{lognorm}(A(s))\le\xi_A(s)$, $\mathrm{lognorm}(B(s))\le\xi_B(s)$) accessed through exact block-encodings of $\sum_j|j\rangle\langle j|\otimes A(\tau_j)/a$ (likewise $B$, $C$), of $1\otimes D/d$ and state preparations, it outputs $z$ with $|z-\langle\phi|X(t)|\psi\rangle|\le\epsilon$ with probability at least $2/3$, $X(t)=W_A(t,0)^\dagger DW_B(t,0)+\int_0^tds\,W_A(t,s)^\dagger C(s)W_B(t,s)$, using at most $C_0\max\{1,g\}$ queries to each of (controlled) $U_\phi,U_\psi,U_C,U_D$, at most $C_0\,g\,t\mu\,\ell(g)\,\ell(t\mu g\ell(g))$ to each of (controlled) $U_A,U_B$ (inverses included), and at most $C_0g\max\{1,t\mu+\mu d/c\}(\ell(t\mu)+\ell(g)+\ell(g_t\Gamma)+\ell(\Gamma_C/(c\mu))+\ell(2^n))^\kappa(1+\mathrm{nanc})$ additional gates.
--
--   Differences from the source:
--   - correction: tµ + µd/c (gate bound) (can fall below 1) → max{1, tµ + µd/c (gate bound)}; reason: P2: at t = 0 the printed bound allows fewer than one query/gate, but estimating ⟨ϕ|D|ψ⟩ to ϵ < d needs Ω(d/ϵ) queries; identical for values ≥ 1, the paper's regime (M = ⌈tµ⌉ > 1)
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: log x, log log x → ℓ(x) = max{1, ln x} and ℓ(ℓ(x)); reason: R2: logarithms in complexity bounds are bounded below by 1
--   - reading: O(cL₂/ϵ) → C₀ · max{1, cL₂/ϵ}; reason: R13: O-notation is about large values; one query is unavoidable when the bound falls below 1
--   - reading: polylog(tµ, cL₂/ϵ, max_s{g_t‖A′(s)‖, g_t‖B′(s)‖, ‖C′(s)‖/(cµ)}) → (ℓ(tµ) + ℓ(cL₂/ϵ) + ℓ(g_tΓ) + ℓ(Γ_C/(cµ)) + ℓ(2ⁿ))^κ with known derivative bounds Γ ≥ ‖A′‖, ‖B′‖ and Γ_C ≥ ‖C′‖; reason: R2/R3 with R12; ℓ(2ⁿ) is the poly(n) gate factor of p. 2
--   - reading: gate counts that ignore the number of block-encoding ancilla qubits ('we will ignore the dependence on a', p. 17) → the gate bound carries a factor (1 + nanc); reason: R8b: the dropped ancilla dependence is at most linear (reflections on the ancilla register)
--   - reading: a time register of J grid points, J polynomial in t, 1/ϵ and the derivative bound → J = 2^r with r chosen by the circuit (existential before the instance), τ_j = j t / J; reason: R9: the grid is part of the algorithm
--   - reading: a ≥ ‖A(t)‖ (> 0) for time-dependent A → ‖A(s)‖ ≤ a for every s ∈ [0,t], with a > 0; reason: R10: the bound is uniform on [0,t]
--   - encoding: A′(s) appears in the bounds (A differentiable on [0,t]) → A is C¹ on [0,t] (entrywise), with derivative bound Γ (`TDCoeff`); reason: the standing assumption of Appendix B, p. 29
--   - encoding: W_A(t,s) = T̃ e^{∫_s^t A} (anti-time-ordered exponential, (B6), (B8)) → any family W with W(s,s) = 1 and ∂_t W(t,s) = W(t,s) A(t) on [0,T]² (`IsTransition`); reason: the ODE (B6) has exactly one solution for continuous A; quantifying over it is the same object
--   - encoding: ξ_A(τ) 'a known function' → an interval-integrable function on [0,t]; reason: makes ∫ξ_A in L₂ meaningful (otherwise the Lean integral is 0)
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
--   - encoding: U_D a block-encoding of D(τ)/d → U_D an exact block-encoding of 1 ⊗ D/d (constant D); reason: (B5), p. 29
--   - encoding: block-encodings using at most a ≥ 0 ancilla qubits → block-encodings with exactly nanc ancilla qubits, for every nanc ≥ 0; reason: every count is covered by its own nanc; the bounds are monotone in nanc
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Theorem 22, p. 44

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit
import Definitions.hex_b3.hex_48.Def_MatDiffQ_TimeDep

open scoped Matrix

namespace MatDiffQ

/-- **Theorem 22** (Cost of estimating a matrix entry in the time-dependent setting (LCHS
approach); arXiv:2605.16195v1, p. 44), **corrected: `tµ + µd/c` in the gate count read as
`max{1, tµ + µd/c}`**. There are universal constants `C₀, κ` such that: for `t ≥ 0`, `ϵ > 0`,
`a, b, c, d > 0`, known (integrable) functions `ξ_A, ξ_B` upper bounding the log-norms of
`A(τ), B(τ)` on `[0,t]` and known bounds `Γ ≥ max_s {‖A′(s)‖, ‖B′(s)‖}`, `Γ_C ≥ max_s ‖C′(s)‖`,
with `µ = max{a, b}`,
`L₂ = √(((d/c) e^{2∫₀ᵗ ξ_A} + ∫₀ᵗ ds e^{2∫_s^t ξ_A})((d/c) e^{2∫₀ᵗ ξ_B} + ∫₀ᵗ ds e^{2∫_s^t ξ_B}))`
and `g_t = max{t/a, t/b, t²}`, there is an oracle circuit, with a time grid `J = 2^r` of its
choice, that for every `C¹` instance accessed through (B2)-(B5) estimates
`⟨ϕ|X(t)|ψ⟩ = ⟨ϕ|W_A(t,0)† D W_B(t,0)|ψ⟩ + ∫₀ᵗ ds ⟨ϕ|W_A(t,s)† C(s) W_B(t,s)|ψ⟩` within additive
error `ϵ` with probability at least `2/3`, using `O(cL₂/ϵ)` queries to controlled
`U_ϕ, U_ψ, U_C, U_D` and inverses (each), `O(cL₂/ϵ × tµ × log(cL₂/ϵ) × log(tµcL₂ log(cL₂/ϵ)/ϵ))`
queries to controlled `U_A, U_B` and inverses (each), and
`O(cL₂/ϵ × (tµ + µd/c) × polylog(tµ, cL₂/ϵ, max_s {g_t‖A′(s)‖, g_t‖B′(s)‖, ‖C′(s)‖/(cµ)}))`
additional primitive gates (`log = ℓ`; `O(cL₂/ϵ)` as `C₀ max{1, cL₂/ϵ}`; polylog as `(∑ ℓ)^κ`,
including `ℓ(2ⁿ)`; gate count with the factor `1 + nanc`). -/
theorem theorem_22 :
    ∃ C₀ κ : ℝ, 0 < C₀ ∧ 0 < κ ∧
      ∀ (n nanc : ℕ) (t ε a b c d : ℝ) (ξA ξB : ℝ → ℝ) (Γ ΓC : ℝ),
        0 ≤ t → 0 < ε → 0 < a → 0 < b → 0 < c → 0 < d → 0 ≤ Γ → 0 ≤ ΓC →
        IntervalIntegrable ξA MeasureTheory.volume 0 t →
        IntervalIntegrable ξB MeasureTheory.volume 0 t →
        let μ := max a b
        let L2 := Real.sqrt
          ((d / c * Real.exp (2 * ∫ τ in (0 : ℝ)..t, ξA τ) +
              ∫ s in (0 : ℝ)..t, Real.exp (2 * ∫ τ in s..t, ξA τ)) *
            (d / c * Real.exp (2 * ∫ τ in (0 : ℝ)..t, ξB τ) +
              ∫ s in (0 : ℝ)..t, Real.exp (2 * ∫ τ in s..t, ξB τ)))
        let g := c * L2 / ε
        let gt := max (max (t / a) (t / b)) (t ^ 2)
        ∃ (r : ℕ) (circ : OracleCircuit Orc (widthT n r nanc) ℂ),
          (∀ j ∈ [Orc.phi, Orc.psi, Orc.C, Orc.D],
            (queries circ.gates j : ℝ) ≤ C₀ * max 1 g) ∧
          (∀ j ∈ [Orc.A, Orc.B],
            (queries circ.gates j : ℝ) ≤
              C₀ * g * (t * μ) * ell g * ell (t * μ * g * ell g)) ∧
          (gateCount circ.gates : ℝ) ≤
            C₀ * g * max 1 (t * μ + μ * d / c) *
              (ell (t * μ) + ell g + ell (gt * Γ) + ell (ΓC / (c * μ)) + ell ((2 : ℝ) ^ n)) ^ κ *
                (1 + nanc) ∧
          ∀ (A B C : ℝ → Op n) (D : Op n) (WA WB : ℝ → ℝ → Op n) (ϕ ψ : Bits n → ℂ)
            (O : ∀ j, Op (widthT n r nanc j)),
            TDCoeff A t a Γ → TDCoeff B t b Γ → TDCoeff C t c ΓC →
            (∀ s ∈ Set.Icc 0 t, LogNormLE (A s) (ξA s)) →
            (∀ s ∈ Set.Icc 0 t, LogNormLE (B s) (ξB s)) →
            IsTransition A t WA → IsTransition B t WB →
            AccessT n r nanc t a b c d A B C D ϕ ψ O →
            2 / 3 ≤ circ.prob O (fun z => ‖z - braket ϕ (solXT C D WA WB t) ψ‖ ≤ ε) := by sorry

end MatDiffQ
