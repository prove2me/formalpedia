-- Prove2me | Theorems.hex_10.hex_a8.Thm_PbitQKD_channel_N_description
-- name    : PbitQKD.channel_N_description
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:06.699193+00:00
-- url     : https://prove2.me/theorems/10a8a98f-3ed1-5a09-aaac-59efdfcb175d
-- title:
--   Sec. IV, Eqs. (21)-(22) (corrected: Eq. (14) Bell states) — the six-branch operation on $BB'$ maps $\Phi\otimes\Phi$ to $\rho_H$
-- statement:
--   Fix $p\in[0,1]$. The six branches of the operation on Bob's $BB'$ — (1a) with probability $p/2$ measure $B'$ and get $|0\rangle$; (1b) get $|1\rangle$ and apply $\sigma_{zB}$; (2) with probability $p/4$ apply $\sigma_{zB}\otimes\sigma_{yB'}$; (3) with probability $p/4$ apply $\sigma_{xB'}$; (4) with probability $1-p$ measure $B'$ with $M_0,M_1$ of (21)-(22), then (4a) apply $\sigma_{xB}$ or (4b) $\sigma_{yB}\otimes\sigma_{zB'}$ — are the Kraus operators $\sqrt{p/2}\,I\otimes|0\rangle\langle0|$, $\sqrt{p/2}\,\sigma_z\otimes|1\rangle\langle1|$, $\sqrt{p/4}\,\sigma_z\otimes\sigma_y$, $\sqrt{p/4}\,I\otimes\sigma_x$, $\sqrt{1-p}\,\sigma_x\otimes M_0$, $\sqrt{1-p}\,\sigma_y\otimes\sigma_zM_1$.
--
--   (a) Applied to $\Phi_{AB}\otimes\Phi_{A'B'}$ the branches give, in order, $\tfrac p4\psi_0\otimes|00\rangle\langle00|$, $\tfrac p4\psi_1\otimes|11\rangle\langle11|$, $\tfrac p4\psi_1\otimes\psi_3$, $\tfrac p4\psi_0\otimes\psi_2$, $\tfrac{1-p}2\psi_2\otimes\chi_+$, $\tfrac{1-p}2\psi_3\otimes\chi_-$ (post-measurement state times probability).
--
--   (b) They form a channel $\mathcal N_0$ ($\sum_jK_j^\dagger K_j=I$), and $(I\otimes\mathcal N_0)(\Phi\otimes\Phi)=\sum_iq_i\psi_i\otimes\rho^{(i)}=\rho_H(p,0)$.
--
--   (c) For every $\kappa\in[0,1]$, with the completely randomizing channel $R(X)=\operatorname{Tr}(X)I_{BB'}/4$: $(1-\kappa)(I\otimes\mathcal N_0)(\Phi\otimes\Phi)+\kappa(I\otimes R)(\Phi\otimes\Phi)=\rho_H(p,\kappa)$.
--
--   Differences from the source:
--   - correction: Eq. (14) prints |ψ_{2,3}⟩ = (|01⟩ ± |01⟩)/√2 → bell 2, bell 3 = (|01⟩ ± |10⟩)/√2 (the Bell states); reason: evidence: Eq. (19) requires |00⟩, |11⟩, ψ2, ψ3 orthonormal and the operational branches (σx_B Φ = ψ2) need the Bell states; the printed vectors are 0 and √2|01⟩, not a Bell basis
--   - reading: (21)-(22) called a POVM M0, M1 → M0, M1 used as measurement (Kraus) operators: outcome probabilities Tr(M_i ρ M_i†), M0†M0 + M1†M1 = I; reason: M0 + M1 ≠ I, while M0†M0 + M1†M1 = I; 'both measurements yield equiprobable outcomes' and the stated post-measurement states need the Kraus reading
--   - encoding: a probabilistic sequence of measurements and Pauli corrections → one Kraus family on BB′, each branch operator multiplied by the square root of its probability; reason: the mixture over branches is the channel Σ_j K_j · K_j†; the branch outputs are the unnormalized post-measurement states
-- source:
--   Horodecki, Horodecki, Horodecki, Leung, Oppenheim, arXiv:quant-ph/0608195v4, Sec. IV, operational description of N, Eqs. (21)-(22) (p. 11), p. 11

import Mathlib
import Definitions.hex_df.hex_7a.Def_PbitQKD_RhoH

open Matrix

namespace PbitQKD

/-- **Sec. IV, operational description of `𝒩`, Eqs. (21)-(22)** (Horodecki, Horodecki, Horodecki,
Leung, Oppenheim, arXiv:quant-ph/0608195v4, p. 11). Fix `p ∈ [0, 1]`; the six branches (1a), (1b),
(2), (3), (4a), (4b) of the operation on Bob's `BB'` are the Kraus operators `krausN0 p` (each
including the square root of its weight, the measurement operators `M_0, M_1` of (21)-(22) followed by
the stated Pauli corrections).
(a) Applied to `Φ_{AB} ⊗ Φ_{A'B'}`, branch `j` gives its post-measurement state times its probability:
`(p/4) ψ_0 ⊗ |00⟩⟨00|`, `(p/4) ψ_1 ⊗ |11⟩⟨11|`, `(p/4) ψ_1 ⊗ ψ_3`, `(p/4) ψ_0 ⊗ ψ_2`,
`((1−p)/2) ψ_2 ⊗ χ_+`, `((1−p)/2) ψ_3 ⊗ χ_−`.
(b) The branches form a quantum channel `𝒩_0` (`Σ_j K_j† K_j = I_{BB'}`) and the mixture of all cases
is exactly the `(1 − κ)` term of `ρ_H`: `(I ⊗ 𝒩_0)(Φ ⊗ Φ) = Σ_i q_i ψ_i ⊗ ρ^(i) = ρ_H(p, 0)`.
(c) For every `κ ∈ [0, 1]`, the convex combination with the completely randomizing channel
`R(X) = Tr(X) I_{BB'}/4` gives `ρ_H`:
`(1 − κ)(I ⊗ 𝒩_0)(Φ ⊗ Φ) + κ (I ⊗ R)(Φ ⊗ Φ) = ρ_H(p, κ)`. -/
theorem channel_N_description (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ j : Fin 6, liftBob (krausN0 p j) * phiPhi * (liftBob (krausN0 p j))ᴴ = branchTarget p j) ∧
    (∑ j : Fin 6, (krausN0 p j)ᴴ * krausN0 p j = 1 ∧
      ∑ j : Fin 6, liftBob (krausN0 p j) * phiPhi * (liftBob (krausN0 p j))ᴴ = rhoH p 0) ∧
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 →
      ((1 - κ : ℝ) : ℂ) • ∑ j : Fin 6, liftBob (krausN0 p j) * phiPhi * (liftBob (krausN0 p j))ᴴ +
        ((κ : ℝ) : ℂ) • randomizeBob phiPhi = rhoH p κ := by sorry

end PbitQKD
