-- Prove2me | Theorems.hex_19.hex_b8.Thm_PlanckThermal_eq_D5
-- name    : PlanckThermal.eq_D5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:18.424357+00:00
-- url     : https://prove2.me/theorems/19b8402d-0163-5bba-ae72-9f89369e5048
-- title:
--   Eq. (D.5) — coherent bound $\tilde\chi^2\ge\sum_{\{ij\}}\frac14\frac{4(p_i-p_j)^2}{(\ln p_i-\ln p_j)^2(p_i+p_j)}$
-- statement:
--   Let $\rho=\sum_ip_i|i\rangle\langle i|$ be a full-rank density matrix and $P$ a set of pairwise non-overlapping pairs $\{i,j\}$ of distinct indices. Then
--
--   $$
--   \tilde\chi^2(\rho)\ge\sum_{\{i,j\}\in P}\frac14\,\frac{4(p_i-p_j)^2}{(\ln p_i-\ln p_j)^2(p_i+p_j)},
--   $$
--
--   a term with $p_i=p_j$ read as its limit $p_i/2$. The bound comes from the off-diagonal perturbations $X'_{ij}=1/2$ on the chosen pairs.
--
--   Differences from the source:
--   - reading: the term $\frac{4(p_i-p_j)^2}{(\ln p_i-\ln p_j)^2(p_i+p_j)}$ at $p_i=p_j$ ($0/0$) → its limit, $\frac14\cdot2p_i=p_i/2$; reason: the text after (D.5): "In the limit of very-close populations each term tends to $\frac12p_i$"
--   - encoding: unordered couples $\{ij\}$ → ordered pairs $(i,j)$, $i\neq j$, whose underlying sets are pairwise disjoint; reason: each couple appears once
--   - encoding: $\rho=e^{-X}/\mathrm{Tr}\,e^{-X}$ → positive definite $\rho$; reason: full rank is the exponential form
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Eq. (D.5), p. SM 7 (PDF p. 14)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_da.hex_09.Def_PlanckThermal_ChiTilde

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Eq. (D.5)** (coherent bound, p. SM 7). For a full-rank density matrix `ρ = Σᵢ pᵢ |i⟩⟨i|` and
any set `P` of pairwise non-overlapping pairs of distinct indices,
`χ̃²(ρ) ≥ Σ_{{i,j} ∈ P} (1/4) · 4(pᵢ − pⱼ)²/((ln pᵢ − ln pⱼ)²(pᵢ + pⱼ))`,
a term with `pᵢ = pⱼ` read as its limit `pᵢ/2`. -/
theorem eq_D5 {d : Type} [Fintype d] [DecidableEq d] (ρ : Matrix d d ℂ) (hρ : IsDensity ρ)
    (hpos : ρ.PosDef) (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (p : d → ℝ)
    (hdiag : ρ = U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ) (P : Finset (d × d))
    (hne : ∀ x ∈ P, x.1 ≠ x.2)
    (hdisj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      Disjoint ({x.1, x.2} : Finset d) ({y.1, y.2} : Finset d)) :
    ∑ x ∈ P, pairTerm (p x.1) (p x.2) ≤ chiTildeRho ρ ^ 2 := by sorry

end PlanckThermal
