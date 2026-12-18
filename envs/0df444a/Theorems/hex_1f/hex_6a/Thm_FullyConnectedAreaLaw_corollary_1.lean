-- Prove2me | Theorems.hex_1f.hex_6a.Thm_FullyConnectedAreaLaw_corollary_1
-- name    : FullyConnectedAreaLaw.corollary_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:27:12.043769+00:00
-- url     : https://prove2.me/theorems/1f6a08e6-c70b-5528-9f09-53966591a44c
-- title:
--   Corollary 1 — logarithmic area law S_{A,B}(Ω) ≤ (|A|/n)(12γg₁d²/Δ)²(8ḡ/Δ) log[(d^{1/2}Δ/ḡ)(Δ/(12γg₁d²))²n] for n ≥ n₀
-- statement:
--   Standing model: $n$ qudits on $\Lambda=\{1,\dots,n\}$ of local dimension $d<n$; $H=\sum_{Z\subseteq\Lambda}h_Z$ with every $h_Z$ Hermitian, supported on $Z$ and $h_Z=0$ for $|Z|>k$; $\|h_{\{i\}}\|\le g_0$ for every $i$ and $\sum_{Z\ni i,i'}\|h_Z\|\le g_1/n$ for every $i\ne i'$ (S.5); $\bar g=g_0+g_1$; $\Omega$ a unit vector with $H\Omega=E_0\Omega$ and $\langle\psi,(H-E_0)\psi\rangle\ge\Delta\|\psi\|^2$ for all $\psi\perp\Omega$, $\Delta>0$; $\gamma=6k^2$; norms of operators are operator norms, logarithms natural.
--
--   Assume $n\ge n_0:=\left(\frac{12\gamma g_1d^2}{\Delta}\right)^2\frac{8\bar g}{\Delta}$. Then for every decomposition $\Lambda=A\cup B$ ($B=\Lambda\setminus A$),
--   $$S_{A,B}(|\Omega\rangle)\le\frac{|A|}{n}\left(\frac{12\gamma g_1d^2}{\Delta}\right)^2\frac{8\bar g}{\Delta}\log\left[\frac{d^{1/2}\Delta}{\bar g}\cdot\left(\frac{\Delta}{12\gamma g_1d^2}\right)^2n\right].$$
--
--   Differences from the source:
--   - generalization: H|Ω⟩ = 0 (Eq. (S.7)) → HΩ = E₀Ω for an arbitrary real E₀; reason: the statement is invariant under shifting H by a constant (absorbed into h_∅, which (S.5) does not constrain); E₀ = 0 is the paper's case
--   - generalization: Δ is the spectral gap of the nondegenerate ground state → Δ > 0 is any lower bound on the gap: ⟨ψ,(H−E₀)ψ⟩ ≥ Δ‖ψ‖² for all ψ ⊥ Ω; reason: the proofs use only (H−E₀)(1−Π_Ω) ≥ Δ(1−Π_Ω) (Eq. (S.48)); taking Δ equal to the gap gives the paper's statement
--   - reading: Σ_{Z∋i,i'} ‖h_Z‖ ≤ g₁/n for all i, i' ∈ Λ (S.5) → for all i ≠ i'; reason: at i = i' the bound would read Σ_{Z∋i}‖h_Z‖ ≤ g₁/n, contradicting the derivation of (S.6), which sums the pair bound over i' ∈ i^c
--   - encoding: unique (nondegenerate) ground state |Ω⟩ → unit vector Ω with HΩ = E₀Ω and the gap inequality on Ω^⊥ (IsGappedGroundState); reason: with Δ > 0 this is exactly nondegeneracy of the lowest eigenvalue together with the gap bound; no instance changes
--   - encoding: the bound for g₁ = 0 or ḡ = 0, where the printed log argument divides by zero → Lean's x/0 = 0 makes the right side 0; reason: then every multi-site term vanishes by (S.5), the unique ground state is a product state and S_{A,B} = 0, so the statement is true there and no defined instance changes
--   - encoding: arbitrary decomposition Λ = A ∪ B → every A ⊆ Λ, with B = Λ ∖ A; reason: a bipartition is determined by A
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Corollary 1, SI p. 5 (PDF 16)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

open Classical

/-- **Corollary 1** (logarithmic area law). arXiv:2411.02140v3, Corollary 1, SI p. 5 (PDF 16).

Standing model as in Lemma 2. If `n ≥ n₀ := (12γg₁d²/Δ)² · 8ḡ/Δ`, then for every `A ⊆ Λ`
(`B = Λ ∖ A`),
`S_{A,B}(|Ω⟩) ≤ (|A|/n) (12γg₁d²/Δ)² (8ḡ/Δ) log[(d^{1/2}Δ/ḡ) · (Δ/(12γg₁d²))² n]`. -/
theorem corollary_1 {n d k : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ)
    (hn : nZero k d g0 g1 Δ ≤ n) (A : Finset (Fin n)) :
    entEntropy Ω A ≤
      ((A.card : ℝ) / n) * (12 * gammaK k * g1 * (d : ℝ) ^ 2 / Δ) ^ 2 * (8 * gbar g0 g1 / Δ) *
        Real.log ((Real.sqrt d * Δ / gbar g0 g1) *
          (Δ / (12 * gammaK k * g1 * (d : ℝ) ^ 2)) ^ 2 * n) := by sorry

end FullyConnectedAreaLaw
