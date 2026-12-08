-- Prove2me | Theorems.hex_00.hex_6c.Thm_MatDiffQ_corollary_14
-- name    : MatDiffQ.corollary_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:15.295573+00:00
-- url     : https://prove2.me/theorems/006c3097-422c-5cf0-8825-8f988264bc85
-- title:
--   Corollary 14 — Õ(min{cL/ϵ·tµ, (c/ϵ)µL̃·L̃·max‖e^{sY}‖·log(tµ)}) queries (corrected: tµ, µL̃ ↦ max{1, ·})
-- statement:
--   There are universal $C_0,\kappa$ such that for all $n,\mathrm{nanc}$, $t\ge0$, $\epsilon>0$, $a,b,c,d>0$, known $\xi_A,\xi_B$, $\tilde L>0$ and $W>0$, with $\mu=\max\{a,b\}$, $L=\max_Y(\int_0^te^{2s\xi_Y}ds+\frac dce^{2t\xi_Y})$, $q=\min\{\frac{cL}{\epsilon}\max\{1,t\mu\},\frac c\epsilon\max\{1,\mu\tilde L\}\tilde LW\ell(t\mu)\}$, $\Lambda_q$ over $\{t,a,b,c,d,\epsilon,L,\tilde L,W\}$ and $\Lambda$ over $\{t,a,b,c,d,\epsilon,L,\tilde L,W,2^n,2^{\mathrm{nanc}}\}$, there is an oracle circuit with at most $C_0q\Lambda_q^\kappa$ queries in total and at most $C_0q\Lambda^\kappa$ additional gates that, for every instance of Problem 1 with $\mathrm{lognorm}(Y)\le\xi_Y$, $\int_0^t\|e^{sY}\|ds+\frac dc\max_s\|e^{sY}\|\le\tilde L$ and $\|e^{sY}\|\le W$ on $[0,t]$ ($Y=A,B$), estimates $\langle\phi|X(t)|\psi\rangle$ within $\epsilon$ with probability at least $2/3$.
--
--   Differences from the source:
--   - correction: tµ and µL̃ (can fall below 1) → max{1, tµ and µL̃}; reason: P2: at t = 0 the printed bound allows fewer than one query/gate, but estimating ⟨ϕ|D|ψ⟩ to ϵ < d needs Ω(d/ϵ) queries; identical for values ≥ 1, the paper's regime (M = ⌈tµ⌉ > 1)
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: log x, log log x → ℓ(x) = max{1, ln x} and ℓ(ℓ(x)); reason: R2: logarithms in complexity bounds are bounded below by 1
--   - reading: Õ(g) / 'polylogarithmic factors' → ≤ C₀ · g · Λ^κ with universal C₀, κ and Λ_q (queries) = ∑ₓ (ℓ(x) + ℓ(1/x)) over t, a, b, c, d, ϵ, L, L̃, W and Λ (gates) over t, a, b, c, d, ϵ, L, L̃, W, 2ⁿ, 2^{nanc}; reason: R3: the hidden factors are polylogarithmic in the statement's parameters; the query bound carries no N or nanc dependence (p. 1: only the gate complexities contain poly(n) factors; Theorems 12-13 count queries independently of n), while the gate bound may carry poly(n, nanc)
--   - reading: 'w.h.p.' (no confidence stated) → success probability at least 2/3; reason: R4: the confidence of Theorems 12, 13 behind Theorem 1
--   - reading: max_{Y,s}‖e^{sY}‖ of the hidden matrices in the bound → a known upper bound passed to the circuit, assumed for every instance; reason: R12: the circuit is chosen before A; the paper does the same for ξ_Y and L̃; exact when the bound is attained
--   - reading: max_{Y} ∫₀ᵗ e^{2sξ_Y} + (d/c) e^{2tξ_Y} → the max over Y of the whole sum; reason: R11 (as in (A132)-(A133))
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
--   - encoding: a ≥ ‖A‖, b ≥ ‖B‖, c ≥ ‖C‖, d ≥ ‖D‖, unit ϕ, ψ → not stated separately: an exact block-encoding of A/a forces ‖A‖ ≤ a and U_ϕ|0⟩ = ϕ forces ‖ϕ‖ = 1; reason: each hypothesis is implied by the access hypothesis; same instances
--   - encoding: block-encodings using at most a ≥ 0 ancilla qubits → block-encodings with exactly nanc ancilla qubits, for every nanc ≥ 0; reason: every count is covered by its own nanc; the bounds are monotone in nanc
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Corollary 14, p. 28

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit

open scoped Matrix

namespace MatDiffQ

/-- **Corollary 14** (Simplified complexity bound in the time-independent setting; more precise
form of Theorem 1; arXiv:2605.16195v1, p. 28), **corrected: `tµ`, `µL̃` read as `max{1, ·}`**.
Let `µ = max{a, b}`, `L̃` a known upper bound on
`max_{Y∈{A,B}} (∫₀ᵗ ds ‖e^{sY}‖ + (d/c) max_{s∈[0,t]} ‖e^{sY}‖)`, `W` a known upper bound on
`max_{Y∈{A,B}, s∈[0,t]} ‖e^{sY}‖`, and `L = max_{Y∈{A,B}} (∫₀ᵗ ds e^{2sξ_Y} + (d/c) e^{2tξ_Y})`
with known log-norm bounds `ξ_A, ξ_B`. Then `⟨ϕ|X(t)|ψ⟩` can be estimated within additive error
`ϵ` (with probability at least `2/3`) using
`Õ(min{cL/ϵ × max{1, tµ}, (c/ϵ) × max{1, µL̃} × L̃ W × log(tµ)})` queries to
`U_ϕ, U_ψ, U_A, U_B, U_C, U_D` and inverses; the number of additional primitive gates is larger by
at most polylogarithmic factors (`Õ` as `Λ^κ` over
`t, a, b, c, d, ϵ, L, L̃, W, 2ⁿ, 2^{nanc}` for the gates and `Λ_q^κ` over
`t, a, b, c, d, ϵ, L, L̃, W` for the queries, `log = ℓ`). -/
theorem corollary_14 :
    ∃ C₀ κ : ℝ, 0 < C₀ ∧ 0 < κ ∧
      ∀ (n nanc : ℕ) (t ε a b c d ξA ξB Lt W : ℝ),
        0 ≤ t → 0 < ε → 0 < a → 0 < b → 0 < c → 0 < d → 0 < Lt → 0 < W →
        let μ := max a b
        let L := max (intExp2 ξA t + d / c * Real.exp (2 * t * ξA))
          (intExp2 ξB t + d / c * Real.exp (2 * t * ξB))
        let q := min (c * L / ε * max 1 (t * μ)) (c / ε * max 1 (μ * Lt) * Lt * W * ell (t * μ))
        let Λq := polyLogArg [t, a, b, c, d, ε, L, Lt, W]
        let Λ := polyLogArg [t, a, b, c, d, ε, L, Lt, W, (2 : ℝ) ^ n, (2 : ℝ) ^ nanc]
        ∃ circ : OracleCircuit Orc (width n nanc) ℂ,
          (totalQueries circ.gates : ℝ) ≤ C₀ * q * Λq ^ κ ∧
          (gateCount circ.gates : ℝ) ≤ C₀ * q * Λ ^ κ ∧
          ∀ (A B C D : Op n) (ϕ ψ : Bits n → ℂ) (O : ∀ j, Op (width n nanc j)),
            Access n nanc a b c d A B C D ϕ ψ O → LogNormLE A ξA → LogNormLE B ξB →
            intExpNorm A t + d / c * maxExpNorm A t ≤ Lt →
            intExpNorm B t + d / c * maxExpNorm B t ≤ Lt →
            (∀ s ∈ Set.Icc 0 t, specNorm (expT s A) ≤ W ∧ specNorm (expT s B) ≤ W) →
            2 / 3 ≤ circ.prob O (fun z => ‖z - braket ϕ (solX A B C D t) ψ‖ ≤ ε) := by sorry

end MatDiffQ
