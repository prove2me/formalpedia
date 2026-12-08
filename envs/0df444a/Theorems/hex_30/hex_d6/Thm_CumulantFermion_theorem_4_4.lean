-- Prove2me | Theorems.hex_30.hex_d6.Thm_CumulantFermion_theorem_4_4
-- name    : CumulantFermion.theorem_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:57.849131+00:00
-- url     : https://prove2.me/theorems/30d602cd-0cb6-5559-859a-67be05b7f6fa
-- title:
--   Theorem 4.4 (corrected: diagonal blocks $G_{0^-}$, signs $(-1)^{m(m+1)/2}$ and the full Laplace sign) — tree-determinant expansion of $E_c$
-- statement:
--   For a finite mode set $\Omega$, Hermitian $h$, $\beta\ge0$, $s\ge1$ terms $P_1..P_s$ with $m_{P_i}\ge1$ and pairwise distinct times $\tau_i\in[0,\beta]$: $E_c(\{P_i,\tau_i\}_{i\in[s]})=\sum_{T\in\mathcal T([s])}\sum_{\chi\in\mathcal A(T)}\big(\prod_{i}(-1)^{m_{P_i}(m_{P_i}+1)/2}\big)\prod_{(i,j)\in T}g_{\tau_i,\tau_j}(P_i,P_j,\chi_{ij})\,h_\tau(P_1..P_s,T,\chi)$, where $h_\tau=\sum_{\omega\in\mathcal S(T)}\int_{[0,1]^{s-1}}p_{T,\omega}(t)\,D(T,\chi,\omega,t)\,dt$ and $D$ is the signed minor of the weighted matrix $[a(\omega,t)_{ij}\hat G_{\tau_i-\tau_j}(P_i^-,P_j^+)]$ (diagonal blocks $G_{0^-}$) at the rows and columns contracted by $\chi$: the determinant of the submatrix with those rows and columns deleted times $(-1)^{\sum_e(a_e+b_e)}\mathrm{sgn}\,\pi_\chi$, $\pi_\chi$ matching the deleted rows to the deleted columns in sorted order.
--
--   Differences from the source:
--   - correction: α_{T,χ} = (−1)^{s−1} Π α_{P_i} Π α_{χ_ij} with α_P = (−1)^{m_P(m_P−1)/2}, α_χ = (−1)^{Σ_{r<i} m_r + Σ_{r<j} m_r + k + l}, det of the submatrix of (20) with diagonal blocks G_0 → sign Π_i (−1)^{m_{P_i}(m_{P_i}+1)/2} times the signed minor (submatrix determinant times (−1)^{Σ(a+b)} sgn π_χ) of the weighted matrix with diagonal blocks G_{0⁻}; no (−1)^{s−1}; reason: printed identity false: (i) s = 1, m = 1, P = ((b),(a)): E_c = ⟨ψ_b†ψ_a⟩₀ = ((1+e^{βh})^{−1})_{ab} but the printed right side is g_0(a,b) = ((1+e^{−βh})^{−1})_{ab} (one mode, h = (ε) ≠ 0); (ii) s = 2, one mode, h = 0, P_1 = P_2 = ((a),(a)), τ_1 > τ_2: E_c = 1/2 − 1/4 = 1/4 but the printed formula gives −1/4; (iii) for s ≥ 3 the Grassmann formula (66) misses the sign of the pairing permutation (∫ φ⁻₁φ⁺₂φ⁻₂φ⁺₁ e^{…} = −det, printed +det). The corrected identity was checked against exact Fock-space cumulants for s ≤ 4 (MODERATION_NOTES.md)
--   - reading: times τ_i ∈ [0,β], T unspecified at ties → pairwise distinct τ_i ∈ [0, β]; reason: T is ambiguous at equal times; under the τ-integral ties are a null set
--   - encoding: det G(T, χ, ω, t, ·) of the submatrix with the contracted rows/columns deleted, with its sign in α_{T,χ} → signedMinor W (annSlot χ) (creSlot χ) = Σ_{σ: σ(a_e) = b_e} sgn σ Π_{x ∉ a} W_{x,σ x}; reason: equals the submatrix determinant times its Laplace sign; avoids fixing a global order of the slots
--   - encoding: labelled trees, assignments χ_ij = (σ,k,l), growing paths ω with t ∈ [0,1]^{s−1} → T : SimpleGraph (Fin s) with IsTree; χ on the edges (i<j) with σ = +1 as true; ω a permutation with ω 0 = 0 and each later vertex adjacent to an earlier one; t : Fin (s−1) → ℝ; reason: same objects, 0-based
--   - generalization: Ω = Λ × {↑,↓} for a finite lattice Λ ⊂ ℤ^d, N = |Ω| → any finite mode type Ω, N = Fintype.card Ω; reason: the statement uses no lattice structure; Ω = Λ × {↑,↓} is the special case
--   - encoding: fermionic Fock space with CAR operators ψ_a, ψ_a† on Ω → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2, the mode a placed at position Fintype.equivFin Ω a; reason: every ordering of the modes gives a unitarily equivalent CAR representation; traces, Gibbs expectations and Green's functions are unchanged
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Theorem 4.4, p. 43

import Definitions.hex_41.hex_53.Def_CumulantFermion_Tree

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- **Theorem 4.4** (tree-determinant expansion of the cumulant), corrected. For terms `P_1, …, P_s`
(`s ≥ 1`, `m_{P_i} ≥ 1`) and pairwise distinct times `τ_i ∈ [0, β]`,
`E_c({P_i, τ_i}_{i∈[s]}) = Σ_{T ∈ 𝒯([s])} Σ_{χ ∈ 𝒜(T)} (Π_i α'_{P_i}) Π_{(i,j)∈T} g_{τ_i,τ_j}(P_i, P_j, χ_ij) h_τ(P_1..P_s, T, χ)`
with `α'_P = (−1)^{m_P(m_P+1)/2}`, `h_τ = Σ_{ω ∈ 𝒮(T)} ∫_{[0,1]^{s−1}} p_{T,ω}(t) D(T, χ, ω, t) dt` and `D` the
signed minor (the determinant of the weighted matrix (20) with the contracted rows and columns deleted,
times its Laplace sign `(−1)^{Σ(a+b)} sgn π`) of the weighted matrix with diagonal blocks `G_{0⁻}`. The
printed signs `α_{T,χ}` and diagonal blocks `G_0` make the identity false (`s = 1`, `m = 1`; `s = 2`,
one mode, `h = 0`) (arXiv:2512.12010v2, Theorem 4.4, p. 43; Section 3.1, pp. 17–19). -/
theorem theorem_4_4 {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β) (s : ℕ) (hs : 1 ≤ s) (Q : Fin s → Term Ω) (hm : ∀ i, 1 ≤ (Q i).m)
    (τ : Fin s → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 β) (hinj : Function.Injective τ) :
    Ecum β h Q τ Finset.univ = ∑ T : TreeOn s, treeSum β h Q τ T.1 := by sorry

end CumulantFermion
