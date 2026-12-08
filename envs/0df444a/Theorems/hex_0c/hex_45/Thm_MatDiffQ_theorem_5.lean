-- Prove2me | Theorems.hex_0c.hex_45.Thm_MatDiffQ_theorem_5
-- name    : MatDiffQ.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:18:47.432067+00:00
-- url     : https://prove2.me/theorems/0c45f11b-5e0e-54b6-990c-747e588d474f
-- title:
--   Theorem 5 — linear-systems history-state preparation: O(κ̂ log(1/ϵ)) U_x queries, extra log for U_A, log² for gates
-- statement:
--   There are universal $C_0$ and $p_*>0$ such that for all $n,\mathrm{nanc}$, $a>0$, $t>0$ with $M=\lceil ta\rceil>1$, $R\ge1$, $\epsilon_{\rm hist}>0$ and known $W$, $I_A$, with $\hat\kappa=aI_A+RW$, there is a circuit on $n$ system, $\lceil\log_2(M+R)\rceil$ clock and some flag/work qubits such that for every $A$ with $0<\|A\|$, every exact block-encoding $U_A$ of $A/a$ (nanc ancillas) and every $U_x$ with $U_x|0\rangle=|x_{\rm in}\rangle$, if $\max_{s\in[0,t]}\|e^{sA}\|\le W$ and $\int_0^t\|e^{sA}\|ds\le I_A$, then for some $p_0\in[p_*,1]$ the state $U|0\rangle$ is within $\epsilon_{\rm hist}$ of $\sqrt{p_0}|0\rangle_a N_A^{-1/2}(\sum_{m<M}|m\rangle e^{tmA/M}|x_{\rm in}\rangle+\sum_{m=M}^{M+R-1}|m\rangle e^{tA}|x_{\rm in}\rangle)+|0^\perp\rangle$; it makes at most $C_0\hat\kappa\ell(1/\epsilon_{\rm hist})$ queries to $U_x$ and inverse, at most $C_0\hat\kappa\ell(1/\epsilon_{\rm hist})\ell((at+R)W/\epsilon_{\rm hist})$ to $U_A$ and inverse, and at most $C_0\hat\kappa\ell(1/\epsilon_{\rm hist})\ell((at+R)W/\epsilon_{\rm hist})^2(1+\mathrm{nanc})$ additional gates.
--
--   Differences from the source:
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: log x, log log x → ℓ(x) = max{1, ln x} and ℓ(ℓ(x)); reason: R2: logarithms in complexity bounds are bounded below by 1
--   - reading: ∫₀ᵗ‖e^{sA}‖ds and max_s‖e^{sA}‖ of the hidden matrices in the bound → a known upper bound passed to the circuit, assumed for every instance; reason: R12: the circuit is chosen before A; the paper does the same for ξ_Y and L̃; exact when the bound is attained
--   - reading: 'p₀ > 0 is a constant' (p_A, p_B) → p₀ ≥ p_* for a universal p_* > 0, p₀ ≤ 1, chosen after the instance; reason: R6
--   - reading: gate counts that ignore the number of block-encoding ancilla qubits ('we will ignore the dependence on a', p. 17) → the gate bound carries a factor (1 + nanc); reason: R8b: the dropped ancilla dependence is at most linear (reflections on the ancilla register)
--   - encoding: U|0⟩_a|0⟩_clock|0⟩_hist ≈ (target) + |0⊥⟩, with |0⊥⟩ orthogonal to |0⟩_a → the component of U|0⟩ on which all flag/work wires are 0 is within ϵ of the target (`PrepWithin`); reason: the best |0⊥⟩ is the flag-≠0 component of U|0⟩, so the two conditions are equivalent
--   - encoding: the clock register |m⟩ (log₂(M+R) qubits) → ⌈log₂(M+R)⌉ qubits holding m in binary; prepared states must vanish on clock values ≥ M+R, block-encoded clock operators are compared on clock values < M+R (`PrepWithin`, `IsClockBlockEncoding`); reason: the paper's states and operators live on the M+R clock values
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Theorem 5, p. 11

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit

open scoped Matrix

namespace MatDiffQ

/-- **Theorem 5** (History state preparation via the linear systems approach
(time-independent); arXiv:2605.16195v1, p. 11). There are universal constants `C₀` and
`p_* > 0` such that: for `a > 0`, `t > 0` with `M = ⌈ta⌉ > 1`, `R ≥ 1`, `ϵ_hist > 0` and known
bounds `W ≥ max_{s∈[0,t]} ‖e^{sA}‖`, `I_A ≥ ∫₀ᵗ ds ‖e^{sA}‖`, there is a circuit (system `n`
qubits, clock `⌈log₂(M+R)⌉` qubits, flag/work wires) that, for every `A` with `a ≥ ‖A‖ > 0`
meeting the bounds, every block-encoding `U_A` of `A/a` (`nanc` ancillas) and every `U_x` with
`U_x|0⟩ = |x_in⟩`, implements (A3) within `ϵ_hist` in Euclidean distance:
`U|0⟩_a|0⟩_clock|0⟩_hist ≈ √p₀ |0⟩_a N_A^{−1/2} (∑_{m<M} |m⟩ e^{tmA/M}|x_in⟩ +
∑_{m=M}^{M+R−1} |m⟩ e^{tA}|x_in⟩) + |0⊥⟩` for some `p₀ ≥ p_*`, using
`O(κ̂ log(1/ϵ_hist))` queries to `U_x` and its inverse,
`O(κ̂ log(1/ϵ_hist) log((at+R) W/ϵ_hist))` queries to `U_A` and its inverse and
`O(κ̂ log(1/ϵ_hist) log²((at+R) W/ϵ_hist))` additional gates, `κ̂ = a I_A + R W`
(logarithms `ℓ = max{1, ln}`; gate count with the factor `1 + nanc`). -/
theorem theorem_5 :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ pstar : ℝ, 0 < pstar ∧
      ∀ (n nanc : ℕ) (a t : ℝ) (R : ℕ) (ε W IA : ℝ),
        0 < a → 0 < t → 1 < ⌈t * a⌉₊ → 1 ≤ R → 0 < ε →
        ∃ (f : ℕ) (gs : List (Gate Orc (width n nanc) ((n + Nat.clog 2 (⌈t * a⌉₊ + R)) + f))),
          queries gs .B = 0 ∧ queries gs .C = 0 ∧ queries gs .D = 0 ∧ queries gs .psi = 0 ∧
          (queries gs .phi : ℝ) ≤ C₀ * (a * IA + R * W) * ell (1 / ε) ∧
          (queries gs .A : ℝ) ≤
            C₀ * (a * IA + R * W) * ell (1 / ε) * ell ((a * t + R) * W / ε) ∧
          (gateCount gs : ℝ) ≤
            C₀ * (a * IA + R * W) * ell (1 / ε) * ell ((a * t + R) * W / ε) ^ 2 * (1 + nanc) ∧
          ∀ (A : Op n) (x : Bits n → ℂ) (O : ∀ j, Op (width n nanc j)),
            0 < specNorm A → IsBlockEncoding (k := n) (a := nanc) a 0 (O .A) A →
            IsStatePrep (w := n) (O .phi) x →
            (∀ s ∈ Set.Icc 0 t, specNorm (expT s A) ≤ W) → intExpNorm A t ≤ IA →
            ∃ p0 : ℝ, pstar ≤ p0 ∧ p0 ≤ 1 ∧
              PrepWithin (runMat O gs)
                (fun q => (Real.sqrt (p0 / normHist A t ⌈t * a⌉₊ R x) : ℂ) *
                  histVec A t ⌈t * a⌉₊ R x q) ε := by sorry

end MatDiffQ
