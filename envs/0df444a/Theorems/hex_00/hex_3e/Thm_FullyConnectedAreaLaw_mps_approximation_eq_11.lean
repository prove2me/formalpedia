-- Prove2me | Theorems.hex_00.hex_3e.Thm_FullyConnectedAreaLaw_mps_approximation_eq_11
-- name    : FullyConnectedAreaLaw.mps_approximation_eq_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:27:37.619151+00:00
-- url     : https://prove2.me/theorems/003e841e-370e-5501-a261-76dd88f1cea7
-- title:
--   Efficient MPS approximation (Eq. (11)) — ‖Ω − Ω_D‖ ≤ ε with an MPS of bond dimension D ≤ (1+(d−1)n)^{⌊z_ε⌋}, z_ε = max(z̃, (log(C₁/ε)/C₂)²)
-- statement:
--   Standing model: $n$ qudits on $\Lambda=\{1,\dots,n\}$ of local dimension $d<n$; $H=\sum_{Z\subseteq\Lambda}h_Z$ with every $h_Z$ Hermitian, supported on $Z$ and $h_Z=0$ for $|Z|>k$; $\|h_{\{i\}}\|\le g_0$ for every $i$ and $\sum_{Z\ni i,i'}\|h_Z\|\le g_1/n$ for every $i\ne i'$ (S.5); $\bar g=g_0+g_1$; $\Omega$ a unit vector with $H\Omega=E_0\Omega$ and $\langle\psi,(H-E_0)\psi\rangle\ge\Delta\|\psi\|^2$ for all $\psi\perp\Omega$, $\Delta>0$; $\gamma=6k^2$; norms of operators are operator norms, logarithms natural.
--
--   Let $|0\rangle_i$ be top eigenvectors of $\rho_i$ (the setting of Theorem 2; no condition $n\ge n_0$ is imposed). For every $\epsilon>0$ put $z_\epsilon=\max(\tilde z,(\log(C_1/\epsilon)/C_2)^2)$ and $D=\sum_{m=0}^{\lfloor z_\epsilon\rfloor}\binom nm(d-1)^m$. For every arrangement $\sigma$ of the sites in a one-dimensional order there is $|\Omega_D\rangle$ with
--   (i) $\Pi_{\le z_\epsilon}|\Omega_D\rangle=|\Omega_D\rangle$ (supported on the configurations with at most $z_\epsilon$ local deviations),
--   (ii) $\||\Omega\rangle-|\Omega_D\rangle\|\le\epsilon$,
--   (iii) $|\Omega_D\rangle$ an open-boundary matrix product state of bond dimension at most $D$ in the order $\sigma$,
--   and (iv) $D\le(1+(d-1)n)^{\lfloor z_\epsilon\rfloor}$, i.e. $D=n^{O(\log^2(1/\epsilon))}$.
--
--   Differences from the source:
--   - generalization: H|Ω⟩ = 0 (Eq. (S.7)) → HΩ = E₀Ω for an arbitrary real E₀; reason: the statement is invariant under shifting H by a constant (absorbed into h_∅, which (S.5) does not constrain); E₀ = 0 is the paper's case
--   - generalization: Δ is the spectral gap of the nondegenerate ground state → Δ > 0 is any lower bound on the gap: ⟨ψ,(H−E₀)ψ⟩ ≥ Δ‖ψ‖² for all ψ ⊥ Ω; reason: the proofs use only (H−E₀)(1−Π_Ω) ≥ Δ(1−Π_Ω) (Eq. (S.48)); taking Δ equal to the gap gives the paper's statement
--   - reading: Σ_{Z∋i,i'} ‖h_Z‖ ≤ g₁/n for all i, i' ∈ Λ (S.5) → for all i ≠ i'; reason: at i = i' the bound would read Σ_{Z∋i}‖h_Z‖ ≤ g₁/n, contradicting the derivation of (S.6), which sums the pair bound over i' ∈ i^c
--   - encoding: unique (nondegenerate) ground state |Ω⟩ → unit vector Ω with HΩ = E₀Ω and the gap inequality on Ω^⊥ (IsGappedGroundState); reason: with Δ > 0 this is exactly nondegeneracy of the lowest eigenvalue together with the gap bound; no instance changes
--   - encoding: |0⟩_i the Schmidt vector of largest coefficient across i|i^c (footnote *1, (S.65)) → e_i any unit vector maximizing ⟨e,ρ_i e⟩ (IsMeanField), quantified over every such choice; reason: the Schmidt vectors at i are the eigenvectors of ρ_i; when the top eigenvalue is degenerate every choice is covered
--   - reading: choosing z = O(log²(1/ϵ)) ensures ‖Π_{>z}|Ω⟩‖ ≤ ϵ → z_ε = max(z̃, (log(C₁/ε)/C₂)²) with C₁, C₂, z̃ of Theorem 2; reason: the O(·) is made explicit with the constants the paper supplies (Eq. (10) = Theorem 2): z_ε ≤ z̃ + log²(C₁/ε)/C₂²
--   - reading: bond dimension D = n^{O(log²(1/ϵ))} (11) → bond dimension at most D := Σ_{m≤z_ε} C(n,m)(d−1)^m, and D ≤ (1+(d−1)n)^{⌊z_ε⌋}; reason: the paper bounds the bond dimension by this subspace dimension and says it scales as n^{O(z)}; the last clause is that scaling with explicit constants
--   - encoding: MPS with bond dimensions D_j ≤ D, D₀ = D_n = 1 → lᵀ A^{[1]}…A^{[n]} r with D × D matrices (IsMPSInOrder); reason: zero padding and absorbing the boundary row/column into l, r; the two forms describe the same vectors
--   - generalization: Eq. (11) is derived from Eq. (10) = Supplementary Theorem 2, which assumes n ≥ n₀ → no hypothesis n ≥ n₀; reason: for n < n₀ ≤ z̃ ≤ z_ε every configuration has at most n < z_ε deviations, so Π_{≤z_ε} = 1 and Ω_D = Ω satisfies the claim; for n ≥ n₀ the statement is the paper's
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Main result (Eq. (11), Efficient MPS Approximation), p. 4 (PDF 4)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model
import Definitions.hex_6b.hex_4e.Def_FullyConnectedAreaLaw_Robustness
import Definitions.hex_0e.hex_b6.Def_FullyConnectedAreaLaw_Deviation
import Definitions.hex_9b.hex_1d.Def_FullyConnectedAreaLaw_MPS

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

open Classical

/-- **Efficient MPS approximation, Eq. (11).** arXiv:2411.02140v3, main text p. 4 (PDF 4).

Standing model and `e_i` top eigenvectors of `ρ_i` (the setting of Theorem 2; `n ≥ n₀` is not
needed: for `n < n₀ ≤ z̃ ≤ z_ε` the projector `Π_{≤z_ε}` is the identity). For every
`ε > 0`, with `z_ε := max(z̃, (log(C₁/ε)/C₂)²)` and
`D := Σ_{m=0}^{⌊z_ε⌋} C(n, m)(d − 1)^m`, and for every arrangement `σ` of the sites in a
one-dimensional order, there is a vector `Ω_D` supported on the subspace of at most `z_ε`
local deviations (`Π_{≤z_ε}Ω_D = Ω_D`) with `‖Ω − Ω_D‖ ≤ ε`, which is an open-boundary matrix
product state of bond dimension at most `D` in the order `σ`; and `D ≤ (1 + (d − 1)n)^{⌊z_ε⌋}`
(i.e. `D = n^{O(log²(1/ε))}`). -/
theorem mps_approximation_eq_11 {n d k : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ)
    (e : Fin n → Fin d → ℂ) (hmf : IsMeanField Ω e)
    (ε : ℝ) (hε : 0 < ε) (σ : Fin n ≃ Fin n) :
    ∃ ΩD : Vec n d,
      piLe e (max (zTilde k d g0 g1 Δ)
          ((Real.log (C1 k d g0 g1 Δ / ε) / C2 k d g0 g1 Δ) ^ 2)) *ᵥ ΩD = ΩD ∧
      vnorm (Ω - ΩD) ≤ ε ∧
      IsMPSInOrder σ
        (∑ m ∈ Finset.range (⌊max (zTilde k d g0 g1 Δ)
            ((Real.log (C1 k d g0 g1 Δ / ε) / C2 k d g0 g1 Δ) ^ 2)⌋₊ + 1),
          n.choose m * (d - 1) ^ m) ΩD ∧
      (∑ m ∈ Finset.range (⌊max (zTilde k d g0 g1 Δ)
            ((Real.log (C1 k d g0 g1 Δ / ε) / C2 k d g0 g1 Δ) ^ 2)⌋₊ + 1),
          n.choose m * (d - 1) ^ m) ≤
        (1 + (d - 1) * n) ^ ⌊max (zTilde k d g0 g1 Δ)
            ((Real.log (C1 k d g0 g1 Δ / ε) / C2 k d g0 g1 Δ) ^ 2)⌋₊ := by sorry

end FullyConnectedAreaLaw
