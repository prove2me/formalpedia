-- Prove2me | Theorems.hex_28.hex_0e.Thm_SymBreakQGT_lemma_I_3
-- name    : SymBreakQGT.lemma_I_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:10:42.475621+00:00
-- url     : https://prove2.me/theorems/280e37e7-3325-5af1-b3b8-888ac9dd2df3
-- title:
--   Lemma I.3 — K(Z) is anti-Hermitian and K : K_hor → u(H) is a real-linear isomorphism onto u_hor
-- statement:
--   **Lemma I.3** (arXiv:2609.11926v3, SM p. 46). The generator `K(Z)` is anti-Hermitian; the map
--   `K : K_hor → u(H)` is real-linear and an isomorphism onto
--   `u_hor = {G ∈ u(H) : P_a G P_a = 0 ∀ a}` (I.4), i.e. it is injective and its image is the set of
--   anti-Hermitian `M` with `𝒟(M) = 0`.
--
--   Differences from the source:
--   - encoding: the eigenvalue decomposition ρ = Σ μ_k|k⟩⟨k| (non-unique for degenerate spectra) → every eigen-decomposition (μ, e) with IsEigenDecomp; reason: the paper's choice is arbitrary; the statement holds for each
--   - encoding: Z ∈ K_hor, F_hor = Γ_s(K_hor), Φ_Z → coordinates z_kl, (k,l) ∈ J = {μ_k > μ_l}, in the basis E_kl (I.33); F_hor is the |J|-mode Fock space; reason: (I.33)-(I.34) give the identification; ‖Z‖² = Σ|z_kl|²
--   - encoding: isomorphism onto u_hor → injective and image = {M : M† = −M, 𝒟(M) = 0}; reason: definition of u_hor (I.4)
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma I.3, SM p. 46 (PDF 56)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_fb.hex_c2.Def_SymBreakQGT_SDP
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma I.3** (arXiv:2609.11926v3, SM p. 46). The generator `K(Z)` is anti-Hermitian; the map
`K : K_hor → u(H)` is real-linear and an isomorphism onto
`u_hor = {G ∈ u(H) : P_a G P_a = 0 ∀ a}` (I.4), i.e. it is injective and its image is the set of
anti-Hermitian `M` with `𝒟(M) = 0`. -/
theorem lemma_I_3 {d : Type} [Fintype d] [DecidableEq d]
    (ρ₀ : Matrix d d ℂ) (hρ₀ : IsState ρ₀) (μ : d → ℝ)
    (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (he : IsEigenDecomp ρ₀ μ e) :
    (∀ z : JMode μ → ℂ, (Kgen μ e z)ᴴ = -Kgen μ e z) ∧
    (∀ z w : JMode μ → ℂ, Kgen μ e (z + w) = Kgen μ e z + Kgen μ e w) ∧
    (∀ (t : ℝ) (z : JMode μ → ℂ), Kgen μ e ((t : ℂ) • z) = (t : ℂ) • Kgen μ e z) ∧
    (∀ z w : JMode μ → ℂ, Kgen μ e z = Kgen μ e w → z = w) ∧
    (∀ M : Matrix d d ℂ, (∃ z, Kgen μ e z = M) ↔ (Mᴴ = -M ∧ pinch μ e M = 0)) := by sorry

end SymBreakQGT
