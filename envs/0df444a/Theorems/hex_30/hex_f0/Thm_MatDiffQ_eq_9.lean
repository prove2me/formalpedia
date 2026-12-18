-- Prove2me | Theorems.hex_30.hex_f0.Thm_MatDiffQ_eq_9
-- name    : MatDiffQ.eq_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:18:26.735114+00:00
-- url     : https://prove2.me/theorems/30f06a93-5c26-55b3-914e-b6401a27e82e
-- title:
--   Eq. (9) (with Eq. (7)) — ∫₀ᵗ e^{(t−s)A†}Ce^{(t−s)B} = ∑_m e^{tA†m/M}I_Ce^{tBm/M} and ⟨ϕ|X(t)|ψ⟩ = ⟨ϕ_hist|I|ψ_hist⟩
-- statement:
--   For $t\ge0$, integers $M,R\ge1$, $h=t/M$ and $I_C=\int_0^hd\tau\,e^{\tau A^\dagger}Ce^{\tau B}$: (7) $\int_0^tds\,e^{(t-s)A^\dagger}Ce^{(t-s)B}=\sum_{m=0}^{M-1}e^{tA^\dagger m/M}I_Ce^{tBm/M}$, and (9) $\langle\phi|X(t)|\psi\rangle=\langle\phi_{\rm hist}|I|\psi_{\rm hist}\rangle$ with $|\phi_{\rm hist}\rangle=\sum_{m<M}|m\rangle e^{tAm/M}|\phi\rangle+\sum_{m=M}^{M+R-1}|m\rangle e^{tA}|\phi\rangle$ (likewise $\psi$, $B$) and $I=\sum_{m<M}|m\rangle\langle m|\otimes I_C+\sum_{m=M}^{M+R-1}|m\rangle\langle m|\otimes D/R$.
--
--   Differences from the source:
--   - generalization: M ∼ tµ, R ∼ µd/c → every M ≥ 1 and R ≥ 1; reason: the identities do not use the choice; the paper's M, R are instances
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Eq. (9) (history-state reduction), p. 3

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic

open scoped Matrix

namespace MatDiffQ

/-- **Eqs. (7) and (9)** (arXiv:2605.16195v1, p. 3). For `t ≥ 0`, `M, R ≥ 1`, `h = t/M` and
`I_C = ∫₀ʰ dτ e^{τA†} C e^{τB}`:
(7) `∫₀ᵗ ds e^{(t−s)A†} C e^{(t−s)B} = ∑_{m=0}^{M−1} e^{tA†m/M} I_C e^{tBm/M}`, and
(9) `⟨ϕ|X(t)|ψ⟩ = ⟨ϕ_hist| I |ψ_hist⟩` exactly, with the history vectors
`|ϕ_hist⟩ = ∑_{m<M} |m⟩ e^{tAm/M}|ϕ⟩ + ∑_{m=M}^{M+R−1} |m⟩ e^{tA}|ϕ⟩` (likewise `ψ`, `B`) and
`I = ∑_{m<M} |m⟩⟨m| ⊗ I_C + ∑_{m=M}^{M+R−1} |m⟩⟨m| ⊗ D/R` (Eq. (8)). -/
theorem eq_9 {ι : Type} [Fintype ι] [DecidableEq ι] (A B C D : Matrix ι ι ℂ) (t : ℝ)
    (ht : 0 ≤ t) (M R : ℕ) (hM : 1 ≤ M) (hR : 1 ≤ R) (ϕ ψ : ι → ℂ) :
    matInt (fun s => expT (t - s) Aᴴ * C * expT (t - s) B) 0 t =
      ∑ m ∈ Finset.range M, expT (t * m / M) Aᴴ * ICmat A B C (t / M) * expT (t * m / M) B ∧
    braket ϕ (solX A B C D t) ψ =
      star (histVec A t M R ϕ) ⬝ᵥ (Ibig A B C D t M R *ᵥ histVec B t M R ψ) := by sorry

end MatDiffQ
