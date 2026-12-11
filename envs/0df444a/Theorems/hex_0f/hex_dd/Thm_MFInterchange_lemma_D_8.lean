-- Prove2me | Theorems.hex_0f.hex_dd.Thm_MFInterchange_lemma_D_8
-- name    : MFInterchange.lemma_D_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:25.526399+00:00
-- url     : https://prove2.me/theorems/0fdd1031-df35-5aea-ae10-e80e036a51e7
-- title:
--   Lemma D.8 — one-well regimes: simple legal paths to $R_n(m_\beta)$ losing at most $(7(d-1)\log n+C_{\beta,d})/n$ of free energy
-- statement:
--   Setting (Section 2, p. 8): integers $n\ge 2$, $d\ge 2$, $\mathcal H=(\mathbb C^d)^{\otimes n}$ (operators are complex matrices indexed by words $[n]\to[d]$), $T_{ij}$ the swap of factors $i,j$, $H=-\frac1n\sum_{i<j}T_{ij}$, Gibbs state $\rho=e^{-\beta H}/\mathrm{Tr}\,e^{-\beta H}$, KMS inner product $\langle X,Y\rangle_\rho=\mathrm{Tr}(\rho^{1/2}X^\dagger\rho^{1/2}Y)$. $\lambda_1,\dots,\lambda_{d^2-1}$ are traceless Hermitian $d\times d$ matrices with $\mathrm{Tr}(\lambda_\alpha\lambda_\beta)=2\delta_{\alpha\beta}$ (2.22); $J^\alpha_i=(2d)^{-1/2}\lambda_\alpha^{(i)}$; $\mathcal L_{\rm loc}$ is the Davies generator (Definition 2.5, Heisenberg picture) of $H$ with the jumps $\{J^\alpha_i\}$ and the Metropolis weight $\gamma(\omega)=\min\{1,e^{-\beta\omega}\}$; Bohr components use the energy eigenprojections of $H$. $\Omega_{n,d}$ is the set of Young diagrams with $n$ boxes and at most $d$ rows, $\Pi_\lambda$ the projector onto $V^\lambda\otimes W^\lambda$. $\mathrm{gap}(\mathcal L)$ is the smallest non-zero eigenvalue of $-\mathcal L$.
--
--   Let $d\ge3$ and $\beta>0$ with $\beta<\beta_{\min}(d)$ or $\beta>d$, and let $m_\beta$ be a (hence the unique) local maximizer of $F_\beta$ on $\Delta^\downarrow_d$. There is $C$ (depending on $\beta,d$) such that for every $n\ge14(d-1)$: $\lambda^{(m)}:=R_n(m_\beta)\in\Omega_{n,d}$ (the decreasing rearrangement of $\hat R_n(m_\beta)$, $\hat R_n(x)_i=\lfloor nx_i\rfloor$ for $i<d$, $\hat R_n(x)_d=n-\sum_{i<d}\lfloor nx_i\rfloor$) and for every $\lambda\in\Omega_{n,d}$ there are pairwise distinct $\lambda=\eta_0,\dots,\eta_\ell=\lambda^{(m)}$ with $\eta_j\sim\eta_{j+1}$ and $F_\beta(x_{\eta_j})\ge F_\beta(x_\lambda)-\frac{7(d-1)\log n+C}n$ for all $j\le\ell$.
--
--   Differences from the source:
--   - encoding: β_min(d) = min_{r>1} β_d(r) → βmin d = sInf {β_d(r) : r > 1}; reason: the minimum is attained for d ≥ 3 (Section C.2), so infimum = minimum
--   - encoding: λ^{(m)} := R_n(m_β) → ∃ λ^{(m)} with IsRounding n m λ^{(m)} (its row multiset equals the entry multiset of R̂_n(m_β)); reason: a diagram is determined by its sorted rows, so this λ^{(m)} is exactly R_n(m_β); it exists since R̂_n(x) has non-negative entries summing to n
--   - encoding: m_β "the unique local maximum" → any local maximizer m of F_β on Δ↓_d (hypothesis); reason: in these regimes the local maximizer is unique (Section C.2), so no instance changes
--   - encoding: a simple legal path Γ_λ → a sequence η_0, …, η_ℓ, pairwise distinct, consecutive terms ∼-related; reason: definition of simple legal path (p. 33)
-- source:
--   Escobar, Lin, Ragone, Stubbs, On the Metastability of the Mean-Field Interchange Model for Local Dimension ≥3, arXiv:2610.01987v2, Lemma D.8, p. 37

import Mathlib
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open Matrix Filter Topology

namespace MFInterchange

/-- **Lemma D.8** (arXiv:2610.01987v2, p. 37). If `0 < β < β_min(d)` or `β > d`, `m_β` is the
(unique) local maximizer of `F_β` on `Δ↓_d` and `λ^{(m)} = R_n(m_β)`, then for `n ≥ 14(d−1)` and every
`λ` there is a simple legal path from `λ` to `λ^{(m)}` along which
`F_β(x_η) ≥ F_β(x_λ) − (7(d−1) log n + C_{β,d})/n`, `C_{β,d}` independent of `n`. -/
theorem lemma_D_8 (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 < β) (hreg : β < βmin d ∨ (d : ℝ) < β)
    (m : Fin d → ℝ) (hm : m ∈ localMaxSet d β) :
    ∃ C : ℝ, ∀ n : ℕ, 14 * (d - 1) ≤ n → ∃ lamm : Omega d n, IsRounding n m lamm ∧
      ∀ lam : Omega d n, ∃ (ℓ : ℕ) (η : ℕ → Omega d n), η 0 = lam ∧ η ℓ = lamm ∧
        IsLegalPath η ℓ ∧ (∀ i ≤ ℓ, ∀ j ≤ ℓ, η i = η j → i = j) ∧
        ∀ j ≤ ℓ, Fβ β (xOf lam) - (7 * ((d : ℝ) - 1) * Real.log n + C) / n ≤ Fβ β (xOf (η j)) := by sorry

end MFInterchange
