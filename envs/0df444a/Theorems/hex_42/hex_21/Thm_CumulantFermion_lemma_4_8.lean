-- Prove2me | Theorems.hex_42.hex_21.Thm_CumulantFermion_lemma_4_8
-- name    : CumulantFermion.lemma_4_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:56.344289+00:00
-- url     : https://prove2.me/theorems/42219dea-ef4f-52d9-a00c-fedf3f34c482
-- title:
--   Lemma 4.8 (Dyson expansion) — $Z/Z_0=\sum_{s\ge0}\frac{(-1)^s}{s!}\sum_{P_1..P_s}v_{P_1}\cdots v_{P_s}\int_{[0,\beta]^s}\langle T(\Psi_{P_1}(\tau_1)\cdots\Psi_{P_s}(\tau_s))\rangle_0\,d\tau$
-- statement:
--   For a finite mode set $\Omega$, Hermitian $h$, $\beta\ge0$ and a finite family of terms $P$ ($m_P\ge1$) with complex coefficients $v_P$, the series $\sum_{s\ge0}\frac{(-1)^s}{s!}\sum_{P_1,\dots,P_s\in\mathcal P}v_{P_1}\cdots v_{P_s}\int_{[0,\beta]^s}\langle T(\Psi_{P_1}(\tau_1)\cdots\Psi_{P_s}(\tau_s))\rangle_0\,d\tau$ converges to $Z/Z_0=\mathrm{Tr}\,e^{-\beta(H_0+V)}/\mathrm{Tr}\,e^{-\beta H_0}$.
--
--   Differences from the source:
--   - generalization: Ω = Λ × {↑,↓} for a finite lattice Λ ⊂ ℤ^d, N = |Ω| → any finite mode type Ω, N = Fintype.card Ω; reason: the statement uses no lattice structure; Ω = Λ × {↑,↓} is the special case
--   - encoding: fermionic Fock space with CAR operators ψ_a, ψ_a† on Ω → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2, the mode a placed at position Fintype.equivFin Ω a; reason: every ordering of the modes gives a unitarily equivalent CAR representation; traces, Gibbs expectations and Green's functions are unchanged
--   - encoding: the list 𝒫 of multi-indices P with coefficients v_P → a finite index type ι with terms P : ι → Term Ω (repeats allowed) and coefficients v : ι → ℂ; P_1..P_s ∈ 𝒫 is p : Fin s → ι; reason: same lists and sums
--   - encoding: time ordering T at equal times (unspecified) → stable sort: equal times keep increasing index order; reason: the equal-time set is a null set in every τ-integral, so integrals do not depend on the rule
--   - encoding: Z/Z₀ = Σ_{s=0}^∞ … → HasSum of the s-th terms (s = 0 term is 1) with sum Z/Z₀; reason: the series converges; HasSum states convergence and the value
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Lemma 4.8, p. 47

import Definitions.hex_78.hex_d0.Def_CumulantFermion_Series

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- **Lemma 4.8** (Dyson expansion). For every Hermitian `h`, `β ≥ 0` and every finite family of terms
`P_p` (`m_{P_p} ≥ 1`) with complex coefficients `v_p`, the series
`Σ_{s ≥ 0} ((−1)^s/s!) Σ_{P_1,…,P_s} v_{P_1}⋯v_{P_s} ∫_{[0,β]^s} ⟨T(Ψ_{P_1}(τ_1)⋯Ψ_{P_s}(τ_s))⟩₀ dτ`
converges to `Z/Z₀ = Tr e^{−β(H₀+V)} / Tr e^{−βH₀}` (arXiv:2512.12010v2, Lemma 4.8, p. 47). -/
theorem lemma_4_8 {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β) {ι : Type} [Fintype ι] (P : ι → Term Ω) (hm : ∀ p, 1 ≤ (P p).m)
    (v : ι → ℂ) :
    HasSum (fun s : ℕ => dysonTerm β h P v s)
      (partFn β (H0op h + Vop P v) / partFn β (H0op h)) := by sorry

end CumulantFermion
