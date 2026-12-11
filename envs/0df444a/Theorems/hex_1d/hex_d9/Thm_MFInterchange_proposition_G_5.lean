-- Prove2me | Theorems.hex_1d.hex_d9.Thm_MFInterchange_proposition_G_5
-- name    : MFInterchange.proposition_G_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:39.967605+00:00
-- url     : https://prove2.me/theorems/1dd97053-0e2f-5896-80c9-5689344007e7
-- title:
--   Proposition G.5 — $\langle O,-\mathcal L_{S_n}O\rangle_\rho\le C_1e^{C_2\beta}\langle O,-\mathcal L_{\rm loc}O\rangle_\rho$, uniformly in $n$
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   For every $d\ge2$ there are $C_1,C_2>0$ such that for every Gell-Mann family, every $n\ge2$, $\beta>0$ and every $O\in B(\mathcal H)$: $\mathrm{Re}\langle O,-\mathcal L_{S_n}(O)\rangle_\rho\le C_1e^{C_2\beta}\,\mathrm{Re}\langle O,-\mathcal L_{\rm loc}(O)\rangle_\rho$.
--
--   Differences from the source:
--   - encoding: the Gell-Mann matrices: traceless Hermitian generators with Tr(λ_αλ_β) = 2δ_αβ, (2.22) → any family `G : GellMann d` with exactly these properties; the statement holds for every such family; reason: (2.22) is the only property the paper requires of the λ_α; any two such families are related by a real orthogonal change of basis
--   - reading: C_1, C_2 "depending only on d and the chosen jump normalization", "uniformly in n" → ∃ C_1 C_2 after d, before the Gell-Mann family, n, β and O; reason: the quantifier order the sentence states
--   - encoding: ⟨O, −L O⟩_ρ → Re⟨O, −L O⟩_ρ; reason: the forms are real for KMS self-adjoint L; Re only fixes the type
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Proposition G.5, p. 46

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Proposition G.5** (arXiv:2610.01987v2, p. 46). There are `C₁, C₂ > 0` depending only on `d`
with `⟨O, −L_{S_n}(O)⟩_ρ ≤ C₁ e^{C₂β} ⟨O, −L_loc(O)⟩_ρ` for every `O`, uniformly in `n`. -/
theorem proposition_G_5 (d : ℕ) (hd : 2 ≤ d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (G : GellMann d) (n : ℕ), 2 ≤ n → ∀ β : ℝ, 0 < β →
      ∀ O : Op d n, (kms β O (-(LSn d n O))).re ≤
        C₁ * Real.exp (C₂ * β) * (kms β O (-(Lloc G β n O))).re := by sorry

end MFInterchange
