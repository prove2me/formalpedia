-- Prove2me | Theorems.hex_2e.hex_21.Thm_WitnessExpansion_theorem_5
-- name    : WitnessExpansion.theorem_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:06.644173+00:00
-- url     : https://prove2.me/theorems/2e210c14-8f84-546b-809c-1d66617de643
-- title:
--   Theorem 5 — WE 2-criterion with the subgroup $G_X$ for odd-prime qudit magic (corrected: $n\ge1$ for $C=1$)
-- statement:
--   Let $q$ be an odd prime and $d=q^n$. For every $n$-qudit state $\rho$, $\|\rho\|^2_{\tilde A_{0_{2n}},G_X,2}=1-2\sum_xW_\rho((0,x))+d\sum_xW_\rho((0,x))^2$ (51); for $n\ge1$ the stabilizer threshold is $C_{\tilde A_{0_{2n}},G_X,2}=1$, there is a state $\rho_2$ with $\|\rho_2\|_{\tilde A,G_X,2}>C_{\tilde A,G_X,2}$ and $\|\rho_2\|_{\tilde A,\mathrm{Cl}_{n,q},3}\le C_{\tilde A,\mathrm{Cl}_{n,q},3}$; and there is a pure non-stabilizer $|\psi_3\rangle$ with $\||\psi_3\rangle\langle\psi_3|\|_{\tilde A,G_X,2}\le C_{\tilde A,G_X,2}$ (52).
--
--   Differences from the source:
--   - encoding: n-qudit Hilbert space (C^q)^{⊗n}, q an odd prime → basis Fin n → ZMod q with [Fact q.Prime] and q ≠ 2; reason: relabelling of the computational basis
--   - encoding: Haar measure of Cl_{n,q} (a compact group containing all global phases) → haarProb (cliffordQ n q), the normalizer of the Heisenberg–Weyl set in U(d); reason: global phases do not change Tr(U†ÃUρ); the normalizer is closed
--   - encoding: WE α-norm ‖ρ‖^α = Tr(E_U[U^{†⊗α}W̃^{⊗α}U^{⊗α}]ρ^{⊗α}) (Eq. (9)) → weMoment = ∫ (Re Tr(U†W̃Uρ))^α dμ_G with a natural power; weNorm = weMoment^{1/α}; reason: Tr(A^{⊗α}B^{⊗α}) = Tr(AB)^α, so the values agree; the trace is real for Hermitian operators and the real part changes nothing
--   - encoding: the groups U_diag(d), U_loc(d,d), G_X, M_n as sets of unitaries → Subgroup.closure of that set in U(D); reason: each set is already a group, so the generated subgroup is the set itself
--   - encoding: normalized Haar measure μ_G of the compact group G → haarProb G: Mathlib's Haar measure of the closure Ḡ normalized to mass 1, pushed forward to U(D); reason: every group of the paper is closed, so Ḡ = G; for a finite group it is the uniform average
--   - encoding: identities for ‖ρ‖^α and C^α → stated for weMoment (= ‖ρ‖^α) and weThreshold^α (or weThresholdR), with sSup over the free set; reason: the free sets are nonempty sets of states on which the norms are bounded, so sSup is the true supremum and (sup x)^α = sup x^α for x ≥ 0
--   - correction: threshold C_{Ã,G_X,2} = 1 for every n-qudit system → stated for n ≥ 1; reason: at n = 0 the space is one-dimensional, A_{0} = T_{0,0} = I and Ã = 0, so every WE norm and the threshold are 0 ≠ 1; the source's proof of the threshold (D30) uses ι = (1,0,…,0) ∈ Z_q^n, which needs n ≥ 1 (boundary convention)
--   - encoding: ‘for any n and q’ (n-qudit systems) → the two existence clauses for n ≥ 1; reason: an n-qudit system has n ≥ 1; at n = 0 the space is one-dimensional and has no non-stabilizer state
-- source:
--   arXiv:2606.27105v1, Theorem 5, p. 9

import Mathlib
import Definitions.hex_d3.hex_62.Def_WitnessExpansion_Qudit

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Theorem 5** (WE 2-criterion with subgroup for odd-prime-dimensional qudit magic),
arXiv:2606.27105v1, p. 9. For `q` an odd prime and `d = q^n`: for every `n`-qudit state `ρ`,
`‖ρ‖²_{Ã_{0_{2n}},G_X,2} = 1 − 2Σ_x W_ρ((0,x)) + dΣ_x W_ρ((0,x))²` (51); for `n ≥ 1` (an `n`-qudit
system; at `n = 0` the seed is `0` and the threshold is `0`) the stabilizer threshold is
`C_{Ã,G_X,2} = 1`, there is a state `ρ_2` detected by this second-order criterion and not
by the third-order Clifford criterion of Theorem 4; and there is a pure non-stabilizer `|ψ_3⟩` with
`‖|ψ_3⟩⟨ψ_3|‖_{Ã,G_X,2} ≤ C_{Ã,G_X,2}` (52). -/
theorem theorem_5 (n q : ℕ) [Fact (Nat.Prime q)] (hq : q ≠ 2) :
    (∀ ρ : Matrix (Qudits n q) (Qudits n q) ℂ, IsState ρ →
      weMoment (wignerSeed n q) (shiftGroup n q) 2 ρ =
        1 - 2 * ∑ x : Qudits n q, wigner ρ (0, x) + (q : ℝ) ^ n * ∑ x : Qudits n q, wigner ρ (0, x) ^ 2) ∧
    (1 ≤ n → weThreshold (wignerSeed n q) (shiftGroup n q) 2 (stabQ n q) = 1) ∧
    (1 ≤ n → ∃ ρ₂ : Matrix (Qudits n q) (Qudits n q) ℂ, IsState ρ₂ ∧
      weThreshold (wignerSeed n q) (shiftGroup n q) 2 (stabQ n q) <
        weNorm (wignerSeed n q) (shiftGroup n q) 2 ρ₂ ∧
      weNorm (wignerSeed n q) (cliffordQ n q) 3 ρ₂ ≤
        weThreshold (wignerSeed n q) (cliffordQ n q) 3 (stabQ n q)) ∧
    (1 ≤ n → ∃ ψ₃ : Qudits n q → ℂ, IsUnitVec ψ₃ ∧ proj ψ₃ ∉ stabPureQ n q ∧
      weNorm (wignerSeed n q) (shiftGroup n q) 2 (proj ψ₃) ≤
        weThreshold (wignerSeed n q) (shiftGroup n q) 2 (stabQ n q)) := by sorry

end WitnessExpansion
