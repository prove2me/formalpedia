-- Prove2me | Theorems.hex_2e.hex_7d.Thm_DepolGaussian_theorem_6
-- name    : DepolGaussian.theorem_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:50:59.181569+00:00
-- url     : https://prove2.me/theorems/2e7dcbac-2e5b-5a8a-8016-77021f88c1fe
-- title:
--   Theorem 6: $|I_c(\rho,\mathcal D_\eta^{\otimes M})-I_c(\rho,\mathcal G_\eta)|\le\Delta_{M,K}\to0$ uniformly on states within the excitation cutoff $K$
-- statement:
--   Fix $0<\eta\le1$ and an excitation cutoff $K$. There are $\Delta_{M,K}\to0$ ($M\to\infty$), independent of the state, such that for every $M\ge K$ and every state $\rho$ on $\mathrm{Sym}^M(\mathbb C^2)$ supported within the Dicke cutoff $F_K=\operatorname{span}\{|D^M_0\rangle,\dots,|D^M_K\rangle\}$ (equivalently, the Fock cutoff), the entropies defining both coherent informations are finite and
--   $$\Big|I_c(\rho,\mathcal D_\eta^{\otimes M})-I_c\big(\rho,\mathcal A_{\frac{1+\eta}{2\eta}}\circ\mathcal L_{\frac{2\eta^2}{1+\eta}}\big)\Big|\le\Delta_{M,K}.\qquad(17)$$
--   Here $\rho$ is given by a purification $\psi\in\mathbb C^r\otimes F_K$, $I_c=S(B)-S(RB)$ in bits, $\mathcal D_\eta^{\otimes M}$ acts on $(\mathbb C^2)^{\otimes M}$ and the Gaussian channel on Fock space.
--
--   Differences from the source:
--   - encoding: 'a natural mapping between the Dicke states and the bosonic Fock states has been assumed' (pp. 3-4); cutoff F_K = span{|0⟩,…,|K⟩} → inputs are matrices on Fin (K+1) placed on |D^M_0⟩,…,|D^M_K⟩ (dickeEmbed) or Fock |0⟩,…,|K⟩ (fockEmbed); outputs on Sym^N are read in Fock space by |D^N_j⟩ ↦ |j⟩ (dickeToFock); reason: the paper's identification, used on inputs and outputs alike; the excitation number of |D^n_k⟩ is k
--   - reading: η not restricted in the statement (standing η ∈ [0,1], p. 9) → 0 < η ≤ 1; reason: G = (1+η)/(2η) is undefined at η = 0; every object of the statement is defined for η ∈ (0,1] (at η = 1, G = 1 and T = 1, so both channels are the identity and the claim holds), and the standing range is η ∈ [0,1] (p. 9), so only η = 0 is excluded
--   - reading: ρ ∈ L(Sym^M(C²)) → ρ a state (given by a unit vector ψ ∈ C^r ⊗ F_K, ρ = Tr_R |ψ⟩⟨ψ|); reason: coherent information is defined for states via purifications (p. 9); every state on F_K has a purification with r = K+1 and I_c does not depend on the purification
--   - reading: 'fixed cutoff K', M → ∞ → K ≤ M; reason: F_K ⊆ Sym^M(C²) needs K ≤ M (Theorem 5's own condition); only large M matter for Δ_{M,K} → 0
--   - encoding: Δ_{M,K} (no dependence on ρ) → ∃ Δ : ℕ → ℝ, Δ → 0, before ∀ ψ; reason: the uniformity the notation Δ_{M,K} and the explicit bound (IV.48) express
--   - encoding: I_c(ρ, N) = S(B) − S(RB), real → cohInfo = difference of the real parts of S(B), S(RB) ∈ [0,∞], with the four entropies asserted finite in the conclusion; reason: makes the real difference faithful: no ⊤ can be read as 0
-- source:
--   arXiv:2609.39747v3, Theorem 6, p. 4

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits
import Definitions.hex_a8.hex_4c.Def_DepolGaussian_Bosonic

set_option autoImplicit false

open Filter Topology

namespace DepolGaussian

/-- Theorem 6 (arXiv:2609.39747v3, p. 4; proved as Theorem IV.6, p. 25). Fix `η ∈ (0,1]` and an
excitation cutoff `K`. There are `Δ_{M,K} → 0` (`M → ∞`), not depending on the state, such that
for all `M ≥ K` and every state `ρ` on `Sym^M(ℂ²)` supported within the Dicke cutoff
`F_K = span{|D^M_0⟩, …, |D^M_K⟩}` (equivalently, under `|D^M_k⟩ ↦ |k⟩`, the Fock cutoff), given
through a purification `ψ ∈ ℂ^r ⊗ F_K` (any finite reference `ℂ^r`), the coherent informations
(bits) through `D_η^{⊗M}` and through `G_η = A_{(1+η)/(2η)} ∘ L_{2η²/(1+η)}` are finite and
`|I_c(ρ, D_η^{⊗M}) − I_c(ρ, G_η)| ≤ Δ_{M,K}`. -/
theorem theorem_6 (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (K : ℕ) :
    ∃ Δ : ℕ → ℝ, Tendsto Δ atTop (𝓝 0) ∧
      ∀ M : ℕ, K ≤ M → ∀ (r : ℕ) (ψ : Fin r × Fin (K + 1) → ℂ), IsUnitVec ψ →
        let ΦD : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ → Matrix (Fin M → Fin 2) (Fin M → Fin 2) ℂ :=
          fun X => mapTpow (depol η) M (symLift M (dickeEmbed K M X))
        let ΦG : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ → Matrix ℕ ℕ ℂ :=
          cutFock K (thermalAtt η)
        entropyB ΦD ψ ≠ ⊤ ∧ entropyRB ΦD ψ ≠ ⊤ ∧ entropyB ΦG ψ ≠ ⊤ ∧ entropyRB ΦG ψ ≠ ⊤ ∧
          |cohInfo ΦD ψ - cohInfo ΦG ψ| ≤ Δ M := by sorry

end DepolGaussian
