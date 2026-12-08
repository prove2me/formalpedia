-- Prove2me | Theorems.hex_16.hex_18.Thm_SchmidtNonAdd_theorem_1
-- name    : SchmidtNonAdd.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:06.886499+00:00
-- url     : https://prove2.me/theorems/1618596d-411f-50e6-a7f2-c6a3234cd273
-- title:
--   Theorem 1 — $r_c(\omega_\alpha^{\otimes n})=r_c(\omega_\alpha)=2$ for $0<\alpha\le2^{1/n}-1$
-- statement:
--   Let $n\ge1$ be an integer and $0<\alpha\le2^{1/n}-1$. For the qubit state $\omega_\alpha=\frac{1-\alpha}2I+\alpha\varphi_2$, with $\omega_\alpha^{\otimes n}$ acting on $(\mathbb C^2)^{\otimes n}$ with the product incoherent basis,
--   $$r_c(\omega_\alpha^{\otimes n})=r_c(\omega_\alpha)=2,$$
--   where $r_c$ is the coherence number (the least $k$ such that the state is a sum of rank-one terms $|v\rangle\langle v|$ with every $v$ having at most $k$ nonzero coordinates).
--
--   Differences from the source:
--   - encoding: n ∈ ℕ with the bound 2^{1/n} − 1 → n : ℕ with 1 ≤ n, 2^{1/n} as a real power; reason: 2^{1/n} is undefined at n = 0; the only excluded case is undefined
--   - encoding: minimum over pure-state ensembles {p_i, |ψ_i⟩} of max_i r(ψ_i) (Eqs. (2), (9)) → least k with ρ = Σ_a |v_a⟩⟨v_a| for a finite family of unnormalized vectors v_a, each of rank ≤ k (sInf over ℕ); reason: v_a = √p_a ψ_a; finite ensembles suffice (Carathéodory); the set is nonempty for every state, so the value is the same
-- source:
--   Q. Yue and E. Chitambar, The Zero-error Entanglement Cost is Highly Non-Additive, arXiv:1808.10516v1, Theorem 1, p. 3 (PDF p. 3)

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

namespace SchmidtNonAdd

/-- arXiv:1808.10516v1, Theorem 1 (p. 3): for every integer `n ≥ 1` and
`0 < α ≤ 2^{1/n} − 1`, `r_c(ω_α^{⊗n}) = r_c(ω_α) = 2`. -/
theorem theorem_1 (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 < α)
    (hα : α ≤ (2 : ℝ) ^ ((1 : ℝ) / n) - 1) :
    coherenceNumber (tensorPow (omega α) n) = 2 ∧ coherenceNumber (omega α) = 2 := by sorry

end SchmidtNonAdd
