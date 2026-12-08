-- Prove2me | Theorems.hex_22.hex_12.Thm_MatDiffQ_lemma_10
-- name    : MatDiffQ.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:15.423116+00:00
-- url     : https://prove2.me/theorems/2212da24-6d15-5edc-b49f-e87e542c8e2c
-- title:
--   Lemma 10 — (λ, (2K+1)nanc + 2⌈log₂K⌉, ϵ)-block-encoding of Ĩ_C with λ ≤ che², 2K queries
-- statement:
--   There is a universal $C_0$ such that for all $n,\mathrm{nanc}$, $a,b,c>0$, $h>0$ with $ha,hb\le1$ and $\epsilon_{\rm be}>0$: $\lambda_K:=\sum_{p,q\le K}a^pcb^qh^{p+q+1}/(p!q!(p+q+1))\le che^2$ for every $K$; and for a cutoff $K\ge1$ with $2K\le C_0\ell(ch/\epsilon_{\rm be})/\ell(\ell(ch/\epsilon_{\rm be}))$ and $\|I_C-\tilde I_C\|\le\epsilon_{\rm be}$ whenever $\|A\|\le a,\|B\|\le b,\|C\|\le c$ (Lemma 9), there is a circuit on $n+(2K+1)\mathrm{nanc}+2\lceil\log_2K\rceil$ qubits with $K$ queries to $U_A$, $K$ to $U_B$, one to $U_C$ and at most $C_0K^2\ell(\lambda_K/\epsilon_{\rm be})$ and at most $C_0\ell(\lambda_K/\epsilon_{\rm be})^3$ additional gates that, for all exact block-encodings $U_A,U_B,U_C$ of $A/a,B/b,C/c$ with nanc ancillas, is a $(\lambda_K,(2K+1)\mathrm{nanc}+2\lceil\log_2K\rceil,\epsilon_{\rm be})$-block-encoding of $\tilde I_C$.
--
--   Differences from the source:
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: log x, log log x → ℓ(x) = max{1, ln x} and ℓ(ℓ(x)); reason: R2: logarithms in complexity bounds are bounded below by 1
--   - reading: 2K ⊆ O(log(‖C‖h/ϵ_be)/loglog), 'K is the cutoff in the Taylor series (Lemma 9)' → K is a Lemma-9 cutoff for ϵ_trunc = ϵ_be with 2K ≤ C₀ℓ(ch/ϵ_be)/ℓ(ℓ(ch/ϵ_be)), using the known c ≥ ‖C‖; reason: the circuit is chosen before C (R12); ℓ/ℓℓ is increasing
--   - reading: a ≥ 0 ancilla qubits; a_Ĩ = (2K+1)a + 2⌈log₂K⌉ → nanc ancillas; a_Ĩ = (2K+1)nanc + 2⌈log₂K⌉; reason: R8
--   - encoding: queries to U_A† → queries to U_A (forward, inverse or controlled); reason: U_A† is the inverse of U_A; every use counts
--   - encoding: a ≥ ‖A‖, b ≥ ‖B‖, c ≥ ‖C‖, d ≥ ‖D‖, unit ϕ, ψ → not stated separately: an exact block-encoding of A/a forces ‖A‖ ≤ a and U_ϕ|0⟩ = ϕ forces ‖ϕ‖ = 1; reason: each hypothesis is implied by the access hypothesis; same instances
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Lemma 10, p. 20

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit

open scoped Matrix

namespace MatDiffQ

/-- **Lemma 10** (Block-encoding of `Ĩ_C`; arXiv:2605.16195v1, p. 20). There is a universal
constant `C₀` such that: let `a, b, c > 0`, `h > 0` with `h ≤ min{1/a, 1/b}`, `ϵ_be > 0`. Then
`λ_{Ĩ_C} = ∑_{p,q≤K} a^p c b^q h^{p+q+1}/(p! q! (p+q+1)) ≤ che²` for every cutoff `K`, and for the
Taylor cutoff `K` of Lemma 9 (`2K ≤ C₀ ℓ(ch/ϵ_be)/ℓ(ℓ(ch/ϵ_be))`, `‖I_C − Ĩ_C‖ ≤ ϵ_be` whenever
`‖A‖ ≤ a, ‖B‖ ≤ b, ‖C‖ ≤ c`) there is a circuit on `n + a_Ĩ` qubits,
`a_Ĩ = (2K+1) nanc + 2⌈log₂ K⌉`, using `K` queries to `U_A` (as `U_A†`), `K` to `U_B`, one to
`U_C` and `O(K² log(λ/ϵ_be)) ⊆ O(log³(λ/ϵ_be))` additional gates, which for all block-encodings
`U_A, U_B, U_C` of `A/a, B/b, C/c` (`nanc` ancillas) is a `(λ_{Ĩ_C}, a_Ĩ, ϵ_be)`-block-encoding
of `Ĩ_C` (A64). -/
theorem lemma_10 :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (n nanc : ℕ) (a b c h ε : ℝ),
        0 < a → 0 < b → 0 < c → 0 < h → h * a ≤ 1 → h * b ≤ 1 → 0 < ε →
        (∀ K : ℕ, lamICtilde a b c h K ≤ c * h * Real.exp 2) ∧
        ∃ K : ℕ, 1 ≤ K ∧
          (2 * K : ℝ) ≤ C₀ * ell (c * h / ε) / ell (ell (c * h / ε)) ∧
          (∀ A B C : Op n, specNorm A ≤ a → specNorm B ≤ b → specNorm C ≤ c →
            specNorm (ICmat A B C h - ICtilde A B C h K) ≤ ε) ∧
          ∃ gs : List (Gate Orc (width n nanc) (n + ((2 * K + 1) * nanc + 2 * Nat.clog 2 K))),
            queries gs .A = K ∧ queries gs .B = K ∧ queries gs .C = 1 ∧ queries gs .D = 0 ∧
            queries gs .phi = 0 ∧ queries gs .psi = 0 ∧
            (gateCount gs : ℝ) ≤ C₀ * K ^ 2 * ell (lamICtilde a b c h K / ε) ∧
            (gateCount gs : ℝ) ≤ C₀ * ell (lamICtilde a b c h K / ε) ^ 3 ∧
            ∀ (A B C : Op n) (O : ∀ j, Op (width n nanc j)),
              IsBlockEncoding (k := n) (a := nanc) a 0 (O .A) A →
              IsBlockEncoding (k := n) (a := nanc) b 0 (O .B) B →
              IsBlockEncoding (k := n) (a := nanc) c 0 (O .C) C →
              IsBlockEncoding (k := n) (lamICtilde a b c h K) ε (runMat O gs)
                (ICtilde A B C h K) := by sorry

end MatDiffQ
