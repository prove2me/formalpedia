-- Prove2me | Theorems.hex_13.hex_a4.Thm_FullyConnectedAreaLaw_proposition_1
-- name    : FullyConnectedAreaLaw.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:26:26.373603+00:00
-- url     : https://prove2.me/theorems/13a469d1-c6d6-5cd9-9bbf-367f3b9936db
-- title:
--   Proposition 1 — single-site Schmidt weights λ₀² ≥ 1 − 2δ/Δ and Σ_{j≥1}λ_j² ≤ 2δ/Δ
-- statement:
--   Standing model: $n$ qudits on $\Lambda=\{1,\dots,n\}$ of local dimension $d<n$; $H=\sum_{Z\subseteq\Lambda}h_Z$ with every $h_Z$ Hermitian, supported on $Z$ and $h_Z=0$ for $|Z|>k$; $\|h_{\{i\}}\|\le g_0$ for every $i$ and $\sum_{Z\ni i,i'}\|h_Z\|\le g_1/n$ for every $i\ne i'$ (S.5); $\bar g=g_0+g_1$; $\Omega$ a unit vector with $H\Omega=E_0\Omega$ and $\langle\psi,(H-E_0)\psi\rangle\ge\Delta\|\psi\|^2$ for all $\psi\perp\Omega$, $\Delta>0$; $\gamma=6k^2$; norms of operators are operator norms, logarithms natural.
--
--   Fix a site $i$ and any $\delta$ with $|\langle\Omega|u_i^\dagger Hu_i|\Omega\rangle-\langle\Omega|H|\Omega\rangle|\le\delta$ for every unitary $u_i$ on site $i$ with $u_i\rho_iu_i^\dagger=\rho_i$ (in particular $\delta=\delta_{\rm Rob}$). Let $|\Omega\rangle=\sum_s\lambda_s|s\rangle_i|\phi_s\rangle_{i^c}$ be the Schmidt decomposition across $i|i^c$ with $\lambda_0\ge\lambda_1\ge\cdots$ (S.15), so that $\lambda_0^2=\langle e,\rho_ie\rangle$ for any top eigenvector $e$ of $\rho_i$. Then
--   $$|\lambda_0|^2\ge1-\frac{2\delta}{\Delta},\qquad\sum_{j=1}^{d-1}|\lambda_j|^2=\mathrm{tr}\rho_i-\lambda_0^2\le\frac{2\delta}{\Delta}.$$
--
--   Differences from the source:
--   - generalization: H|Ω⟩ = 0 (Eq. (S.7)) → HΩ = E₀Ω for an arbitrary real E₀; reason: the statement is invariant under shifting H by a constant (absorbed into h_∅, which (S.5) does not constrain); E₀ = 0 is the paper's case
--   - generalization: Δ is the spectral gap of the nondegenerate ground state → Δ > 0 is any lower bound on the gap: ⟨ψ,(H−E₀)ψ⟩ ≥ Δ‖ψ‖² for all ψ ⊥ Ω; reason: the proofs use only (H−E₀)(1−Π_Ω) ≥ Δ(1−Π_Ω) (Eq. (S.48)); taking Δ equal to the gap gives the paper's statement
--   - reading: Σ_{Z∋i,i'} ‖h_Z‖ ≤ g₁/n for all i, i' ∈ Λ (S.5) → for all i ≠ i'; reason: at i = i' the bound would read Σ_{Z∋i}‖h_Z‖ ≤ g₁/n, contradicting the derivation of (S.6), which sums the pair bound over i' ∈ i^c
--   - encoding: unique (nondegenerate) ground state |Ω⟩ → unit vector Ω with HΩ = E₀Ω and the gap inequality on Ω^⊥ (IsGappedGroundState); reason: with Δ > 0 this is exactly nondegeneracy of the lowest eigenvalue together with the gap bound; no instance changes
--   - generalization: δ_Rob (uniform over sites) → any δ bounding the ρ_i-preserving local energy shifts at the one site i (IsRobustAt); reason: δ_Rob bounds them at every site, so δ = δ_Rob is an instance; the proof uses only site i
--   - encoding: λ₀ the largest Schmidt coefficient; Σ_{j≥1}|λ_j|² → λ₀² = ⟨e,ρ_i e⟩ for every top eigenvector e of ρ_i; Σ_{j≥1}|λ_j|² = Re tr ρ_i − λ₀²; reason: the squared Schmidt coefficients are the eigenvalues of ρ_i; no instance changes
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Proposition 1, SI p. 3 (PDF 14)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model
import Definitions.hex_6b.hex_4e.Def_FullyConnectedAreaLaw_Robustness

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

open Classical

/-- **Proposition 1** (single-site Schmidt weights). arXiv:2411.02140v3, Proposition 1, SI p. 3
(PDF 14).

Standing model as in Lemma 2. Fix a site `i` and any `δ` bounding
`|⟨Ω|u_i† H u_i|Ω⟩ − ⟨Ω|H|Ω⟩|` for every unitary `u_i` on site `i` with `u_i ρ_i u_i† = ρ_i`
(e.g. `δ = δ_Rob`). Let `λ₀² = ⟨e, ρ_i e⟩` for a top eigenvector `e` of `ρ_i` (the largest
squared Schmidt coefficient across `i | i^c`). Then `λ₀² ≥ 1 − 2δ/Δ` and
`Σ_{j ≥ 1} λ_j² = tr ρ_i − λ₀² ≤ 2δ/Δ`. -/
theorem proposition_1 {n d k : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ)
    (i : Fin n) (δ : ℝ) (hrob : IsRobustAt (ham h) Ω i δ)
    (e : Fin d → ℂ) (he : IsDominantVec (siteState Ω i) e) :
    1 - 2 * δ / Δ ≤ (expect (siteState Ω i) e).re ∧
    (siteState Ω i).trace.re - (expect (siteState Ω i) e).re ≤ 2 * δ / Δ := by sorry

end FullyConnectedAreaLaw
