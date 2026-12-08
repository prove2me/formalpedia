-- Prove2me | Theorems.hex_3c.hex_60.Thm_SchmidtNonAdd_eq_36
-- name    : SchmidtNonAdd.eq_36
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:40.823366+00:00
-- url     : https://prove2.me/theorems/3c605462-51ae-5228-b678-0d7742984771
-- title:
--   Main result, Eq. (36) — $r_S(\hat\omega_\alpha^{\otimes n})=r_S(\hat\omega_\alpha)=2$ for $0<\alpha\le2^{1/n}-1$
-- statement:
--   Let $n\ge1$ be an integer and $0<\alpha\le2^{1/n}-1$, and let $\hat\omega_\alpha=\frac{1-\alpha}2(|00\rangle\langle00|+|11\rangle\langle11|)+\alpha\Phi_2$ on $\mathbb C^2\otimes\mathbb C^2$, $\Phi_2=|\Phi_2\rangle\langle\Phi_2|$, $|\Phi_2\rangle=(|00\rangle+|11\rangle)/\sqrt2$. Regard $\hat\omega_\alpha^{\otimes n}$ as a bipartite state on $(\mathbb C^2)^{\otimes n}\otimes(\mathbb C^2)^{\otimes n}$ (all first factors against all second factors). Then
--   $$r_S(\hat\omega_\alpha^{\otimes n})=r_S(\hat\omega_\alpha)=2,$$
--   where $r_S$ is the Schmidt number (the least $k$ such that the state is a sum of rank-one terms $|v\rangle\langle v|$ with every $v$ of Schmidt rank at most $k$). Consequently $E_c^{(0)}(\hat\omega_\alpha^{\otimes n})=E_c^{(0)}(\hat\omega_\alpha)=1$ ebit under $E_c^{(0)}=\log_2 r_S$.
--
--   Differences from the source:
--   - encoding: n ∈ ℕ with the bound 2^{1/n} − 1 → n : ℕ with 1 ≤ n, 2^{1/n} as a real power; reason: 2^{1/n} is undefined at n = 0; the only excluded case is undefined
--   - encoding: ω̂_α^{⊗n} as a bipartite state (all A factors against all B factors) → published groupedPower (omegaHat α) n on (Fin n → Fin 2) × (Fin n → Fin 2); reason: the paper's regrouping A^n : B^n, made explicit
--   - encoding: minimum over pure-state ensembles {p_i, |ψ_i⟩} of max_i r(ψ_i) (Eqs. (2), (9)) → least k with ρ = Σ_a |v_a⟩⟨v_a| for a finite family of unnormalized vectors v_a, each of rank ≤ k (sInf over ℕ); reason: v_a = √p_a ψ_a; finite ensembles suffice (Carathéodory); the set is nonempty for every state, so the value is the same
--   - encoding: Schmidt rank: least number of product terms → rank of the coefficient matrix (ψ_{ab}); reason: equal by the singular value decomposition
-- source:
--   Q. Yue and E. Chitambar, The Zero-error Entanglement Cost is Highly Non-Additive, arXiv:1808.10516v1, Main result: Eq. (36) (p. 6), p. 6 (PDF p. 6)

import Mathlib
import Definitions.hex_97.hex_8d.Def_SchmidtNonAdd_Entanglement

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

namespace SchmidtNonAdd

open QAlgorithms.Papers.Independent.Information100.P80 (groupedPower)

/-- arXiv:1808.10516v1, Main result: Eq. (36) (p. 6): for every integer `n ≥ 1` and
`0 < α ≤ 2^{1/n} − 1`, the Schmidt number of `ω̂_α^{⊗n}` (cut `A^n : B^n`) is `2`, the same
as that of `ω̂_α`: `r_S(ω̂_α^{⊗n}) = r_S(ω̂_α) = 2`. -/
theorem eq_36 (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 < α)
    (hα : α ≤ (2 : ℝ) ^ ((1 : ℝ) / n) - 1) :
    schmidtNumber (groupedPower (omegaHat α) n) = 2 ∧ schmidtNumber (omegaHat α) = 2 := by sorry

end SchmidtNonAdd
