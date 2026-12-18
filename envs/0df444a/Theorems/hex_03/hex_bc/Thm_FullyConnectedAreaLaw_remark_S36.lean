-- Prove2me | Theorems.hex_03.hex_bc.Thm_FullyConnectedAreaLaw_remark_S36
-- name    : FullyConnectedAreaLaw.remark_S36
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:26:26.835971+00:00
-- url     : https://prove2.me/theorems/03bca63b-b075-58c1-93ea-9fa50598926d
-- title:
--   Remark after Theorem 1 (Eq. (S.36)) — δ_Rob ≤ min[(12γg₁d²/Δ)²·2ḡ/n, 12γg₁d²(ḡ/(nΔ))^{1/2}]
-- statement:
--   Standing model: $n$ qudits on $\Lambda=\{1,\dots,n\}$ of local dimension $d<n$; $H=\sum_{Z\subseteq\Lambda}h_Z$ with every $h_Z$ Hermitian, supported on $Z$ and $h_Z=0$ for $|Z|>k$; $\|h_{\{i\}}\|\le g_0$ for every $i$ and $\sum_{Z\ni i,i'}\|h_Z\|\le g_1/n$ for every $i\ne i'$ (S.5); $\bar g=g_0+g_1$; $\Omega$ a unit vector with $H\Omega=E_0\Omega$ and $\langle\psi,(H-E_0)\psi\rangle\ge\Delta\|\psi\|^2$ for all $\psi\perp\Omega$, $\Delta>0$; $\gamma=6k^2$; norms of operators are operator norms, logarithms natural.
--
--   $$\delta_{\rm Rob}\le\min\left[\left(\frac{12\gamma g_1d^2}{\Delta}\right)^2\frac{2\bar g}{n},\ 12\gamma g_1d^2\sqrt{\frac{\bar g}{n\Delta}}\right].$$
--
--   Differences from the source:
--   - generalization: H|Ω⟩ = 0 (Eq. (S.7)) → HΩ = E₀Ω for an arbitrary real E₀; reason: the statement is invariant under shifting H by a constant (absorbed into h_∅, which (S.5) does not constrain); E₀ = 0 is the paper's case
--   - generalization: Δ is the spectral gap of the nondegenerate ground state → Δ > 0 is any lower bound on the gap: ⟨ψ,(H−E₀)ψ⟩ ≥ Δ‖ψ‖² for all ψ ⊥ Ω; reason: the proofs use only (H−E₀)(1−Π_Ω) ≥ Δ(1−Π_Ω) (Eq. (S.48)); taking Δ equal to the gap gives the paper's statement
--   - reading: Σ_{Z∋i,i'} ‖h_Z‖ ≤ g₁/n for all i, i' ∈ Λ (S.5) → for all i ≠ i'; reason: at i = i' the bound would read Σ_{Z∋i}‖h_Z‖ ≤ g₁/n, contradicting the derivation of (S.6), which sums the pair bound over i' ∈ i^c
--   - encoding: unique (nondegenerate) ground state |Ω⟩ → unit vector Ω with HΩ = E₀Ω and the gap inequality on Ω^⊥ (IsGappedGroundState); reason: with Δ > 0 this is exactly nondegeneracy of the lowest eigenvalue together with the gap bound; no instance changes
--   - reading: δ_Rob = (S.35) / (S.36) → δ_Rob ≤ …; reason: δ_Rob is the smallest admissible constant and the proof ends 'which is the desired upper bound (S.35) for δ_Rob' (SI p. 9)
--   - reading: δ_Rob of Definition 1 at a site i → δ_Rob the supremum over all sites i and all ρ_i-preserving unitaries u_i; reason: Theorem 1 holds for every site and its consequences (Proposition 4, Theorem 2) use the bound at every site (S.74)
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Remark after Theorem 1 (Eq. (S.36)), SI p. 4 (PDF 15)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model
import Definitions.hex_6b.hex_4e.Def_FullyConnectedAreaLaw_Robustness

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

open Classical

/-- **Remark after Theorem 1, Eq. (S.36)** (refined robustness). arXiv:2411.02140v3, Remark,
SI p. 4 (PDF 15).

Standing model as in Lemma 2. `δ_Rob ≤ min[(12γg₁d²/Δ)² · 2ḡ/n, 12γg₁d² (ḡ/(nΔ))^{1/2}]`. -/
theorem remark_S36 {n d k : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ) :
    deltaRob (ham h) Ω ≤
      min ((12 * gammaK k * g1 * (d : ℝ) ^ 2 / Δ) ^ 2 * (2 * gbar g0 g1 / n))
        (12 * gammaK k * g1 * (d : ℝ) ^ 2 * Real.sqrt (gbar g0 g1 / (n * Δ))) := by sorry

end FullyConnectedAreaLaw
