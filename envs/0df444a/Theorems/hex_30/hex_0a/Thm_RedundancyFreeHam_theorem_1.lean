-- Prove2me | Theorems.hex_30.hex_0a.Thm_RedundancyFreeHam_theorem_1
-- name    : RedundancyFreeHam.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:36.839108+00:00
-- url     : https://prove2.me/theorems/300ac468-876b-508a-a6d8-9d5a55b2a6f9
-- title:
--   Theorem 1 (Robustness of HDQI): $\mathbb E_v[1-F]\le2r$ and $D_{\rm tr}\le\sqrt{\varepsilon_p}+\sqrt{2r/\delta}$
-- statement:
--   Fix $\beta\ge0$, Hermitian Pauli strings $P_1,\dots,P_m$ on $n$ qubits, magnitudes $J_i\ge0$ and a decoder $\mathrm{Dec}$, and let $r=\Pr_{Y\sim\mu_\beta}[\mathrm{Dec}(BY)\ne Y]$. Choose the signs $v_i\in\{\pm1\}$ independently and uniformly, and let $|\psi_{\beta,v}\rangle=|e^{-\beta H_v/2}\rangle/\sqrt{\operatorname{tr}e^{-\beta H_v}}$.
--
--   1. With the exact pilot, the physical output $\rho_v$ of (12) satisfies
--
--   $$\mathbb E_v\bigl[1-\langle\psi_{\beta,v}|\rho_v|\psi_{\beta,v}\rangle\bigr]\le2r\qquad(16).$$
--
--   2. For every $0<\delta<1$ there is a set of sign vectors of probability at least $1-\delta$ such that for every sign vector $v$ in it and every prepared redundancy-free TFD $\sigma$ with squared fidelity $\langle\hat\psi_\beta|\sigma|\hat\psi_\beta\rangle\ge1-\varepsilon_p$, the output $\tilde\rho_v=\Phi_v(\sigma)$ obeys
--
--   $$D_{\rm tr}\bigl(\tilde\rho_v,|\psi_{\beta,v}\rangle\langle\psi_{\beta,v}|\bigr)\le\sqrt{\varepsilon_p}+\sqrt{\frac{2r}\delta}\qquad(17).$$
--
--   Pilot imperfections and decoding failures thus add, and the decoder needs to succeed only on average over the error distribution.
--
--   Differences from the source:
--   - reading: the physical output of (12) and the output ρ̃_v from the prepared TFD → Φ_v(σ): W_A, discard the second register, attach Ψ_ME, coherent decoding (the unitary Σ_b X^{Dec(b)} ⊗ Π_b after phase and controlled P(y)), discard the pilot; ρ_v = Φ_v(|ψ̂_β⟩⟨ψ̂_β|); reason: the algorithmic steps of Section II, p. 3; with the exact pilot this is Tr_1|Ψ_v⟩⟨Ψ_v|
--   - generalization: with probability at least 1 − δ over the signs, for the prepared TFD → one set of signs of probability ≥ 1 − δ that works for every ε_p and every σ of squared fidelity ≥ 1 − ε_p; reason: the proof's Markov step (Appendix A 3) involves only the ideal output and is independent of σ
--   - encoding: signs v_i ∈ {±1} uniform → v_i = (−1)^{v'_i}, v' ∈ {0,1}^m, expectation as the average over 2^m sign vectors; reason: same distribution
--   - encoding: Hermitian Pauli operators P_i (any sign ±) → Pauli strings with phase +1 (pauliString); reason: a sign −P_i is absorbed into the uniformly random sign v_i; the bijection v ↦ v with v_i flipped maps outputs, targets, r and the good set to each other, so no instance changes
-- source:
--   arXiv:2610.03697v1, Theorem 1, p. 4 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Theorem 1, Eqs. (16)-(17), p. 4; Appendix A 3, p. 32)

import Mathlib
import Definitions.hex_6d.hex_61.Def_RedundancyFreeHam_HDQI

open Matrix

namespace RedundancyFreeHam

/-- **Theorem 1** (Robustness of HDQI; arXiv:2610.03697v1, p. 4; proved in Appendix A 3). Fix
`β ≥ 0`, Pauli strings `P_i` on `n` qubits, magnitudes `J_i ≥ 0` and a decoder `Dec`, and let
`r = Pr_{Y∼μ_β}[Dec(BY) ≠ Y]`. With uniformly random signs `v`:
1. with the exact pilot, `E_v[1 − ⟨ψ_{β,v}|ρ_v|ψ_{β,v}⟩] ≤ 2r` (Eq. (16));
2. for every `0 < δ < 1` there is a set of sign vectors of probability at least `1 − δ` on which,
   for every prepared TFD `σ` of squared fidelity `⟨ψ̂_β|σ|ψ̂_β⟩ ≥ 1 − ε_p`, the output satisfies
   `D_tr(Φ_v(σ), |ψ_{β,v}⟩⟨ψ_{β,v}|) ≤ √ε_p + √(2r/δ)` (Eq. (17)). -/
theorem theorem_1 (n m : ℕ) (P : Fin m → Fin n → Fin 4) (J : Fin m → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (β : ℝ) (hβ : 0 ≤ β) (Dec : (Fin n ⊕ Fin n → Fin 2) → (Fin m → Fin 2)) :
    ((2 : ℝ) ^ m)⁻¹ * ∑ v : Fin m → Fin 2,
        (1 - (star (targetTFD P J β v) ⬝ᵥ
          (hdqiChannel P Dec v (proj (relaxedTFD (acGraph P) J β)) *ᵥ targetTFD P J β v)).re) ≤
      2 * decodeFail P J β Dec ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ S : Finset (Fin m → Fin 2), (1 - δ) * (2 : ℝ) ^ m ≤ S.card ∧
      ∀ v ∈ S, ∀ εp : ℝ,
        ∀ σ : Matrix (QBasis (Fin m) × QBasis (Fin m)) (QBasis (Fin m) × QBasis (Fin m)) ℂ,
        IsDensity σ →
        1 - εp ≤ (star (relaxedTFD (acGraph P) J β) ⬝ᵥ (σ *ᵥ relaxedTFD (acGraph P) J β)).re →
        traceDist (hdqiChannel P Dec v σ) (proj (targetTFD P J β v)) ≤
          Real.sqrt εp + Real.sqrt (2 * decodeFail P J β Dec / δ) := by sorry

end RedundancyFreeHam
