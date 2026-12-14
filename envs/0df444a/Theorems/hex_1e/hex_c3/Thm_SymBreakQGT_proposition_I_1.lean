-- Prove2me | Theorems.hex_1e.hex_c3.Thm_SymBreakQGT_proposition_I_1
-- name    : SymBreakQGT.proposition_I_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:10:22.165281+00:00
-- url     : https://prove2.me/theorems/1ec3413b-9714-596d-aae5-ff6fb677df28
-- title:
--   Proposition I.1 — horizontal reduction: ‖(ρ^K_{u,n})^{⊗n} − (ρ^{K_hor}_{u,n})^{⊗n}‖₁ ≤ C_K‖u‖²/√n
-- statement:
--   **Proposition I.1** (horizontal reduction; arXiv:2609.11926v3, SM p. 44). Let `V` be a
--   finite-dimensional normed real vector space and `K : V → u(H)` real-linear (anti-Hermitian values),
--   `K_ver = 𝒟 ∘ K` (spectral pinching of `ρ₀`), `K_hor = K − K_ver`,
--   `ρ^K_{u,n} = e^{n^{−1/2}K(u)} ρ₀ e^{−n^{−1/2}K(u)}` and likewise `ρ^{K_hor}_{u,n}` (I.6). There is a finite
--   constant `C_K`, independent of `n` and `u`, with
--   `‖(ρ^K_{u,n})^{⊗n} − (ρ^{K_hor}_{u,n})^{⊗n}‖₁ ≤ C_K ‖u‖²/√n` for all `n` and `u` (I.7); consequently, for any
--   `ε < 1/4`, `sup_{‖u‖ ≤ n^ε} ‖…‖₁ = O(n^{−1/2+2ε})` (I.8).
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H, H′ and states on them → ℂ^d, ℂ^{d′} for finite types d, d′; states are PSD trace-one matrices; reason: every finite-dimensional Hilbert space is unitarily ℂ^d
--   - encoding: the eigenvalue decomposition ρ = Σ μ_k|k⟩⟨k| (non-unique for degenerate spectra) → every eigen-decomposition (μ, e) with IsEigenDecomp; reason: the paper's choice is arbitrary; the statement holds for each
--   - encoding: K : V → u(H) real-linear, the pinching 𝒟 → K : V →ₗ[ℝ] Matrix with (K v)† = −K v; pinch in an eigenbasis; reason: literal
--   - encoding: "for all n" → n > 0; reason: n^{−1/2} needs n ≥ 1
--   - encoding: an error O(n^{−1/2+κ}) → Asymptotics.IsBigO atTop (resp. ∃ C, ∀ᶠ n, error ≤ C n^{−1/2+κ}, the supremum over the parameter ball inside); reason: definition of O(·); the sup is bounded pointwise in the parameter, avoiding a real ⨆ of an unbounded set
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Proposition I.1, SM p. 44 (PDF 54)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_fb.hex_c2.Def_SymBreakQGT_SDP
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Proposition I.1** (horizontal reduction; arXiv:2609.11926v3, SM p. 44). Let `V` be a
finite-dimensional normed real vector space and `K : V → u(H)` real-linear (anti-Hermitian values),
`K_ver = 𝒟 ∘ K` (spectral pinching of `ρ₀`), `K_hor = K − K_ver`,
`ρ^K_{u,n} = e^{n^{−1/2}K(u)} ρ₀ e^{−n^{−1/2}K(u)}` and likewise `ρ^{K_hor}_{u,n}` (I.6). There is a finite
constant `C_K`, independent of `n` and `u`, with
`‖(ρ^K_{u,n})^{⊗n} − (ρ^{K_hor}_{u,n})^{⊗n}‖₁ ≤ C_K ‖u‖²/√n` for all `n` and `u` (I.7); consequently, for any
`ε < 1/4`, `sup_{‖u‖ ≤ n^ε} ‖…‖₁ = O(n^{−1/2+2ε})` (I.8). -/
theorem proposition_I_1 {d : Type} [Fintype d] [DecidableEq d]
    (ρ₀ : Matrix d d ℂ) (hρ₀ : IsState ρ₀) (μ : d → ℝ)
    (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (he : IsEigenDecomp ρ₀ μ e)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (K : V →ₗ[ℝ] Matrix d d ℂ) (hK : ∀ v, (K v)ᴴ = -K v) :
    let ρK : V → ℕ → Matrix d d ℂ := fun v n => conjBy (unitaryN n (K v)) ρ₀
    let ρKh : V → ℕ → Matrix d d ℂ := fun v n => conjBy (unitaryN n (K v - pinch μ e (K v))) ρ₀
    (∃ CK : ℝ, ∀ n : ℕ, 0 < n → ∀ v : V,
      traceNorm (ShadowTomography.UpperBound.tensorPow (ρK v n) n - ShadowTomography.UpperBound.tensorPow (ρKh v n) n) ≤ CK * ‖v‖ ^ 2 / Real.sqrt n) ∧
    (∀ ε : ℝ, ε < 1 / 4 → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ v : V, ‖v‖ ≤ (n : ℝ) ^ ε →
      traceNorm (ShadowTomography.UpperBound.tensorPow (ρK v n) n - ShadowTomography.UpperBound.tensorPow (ρKh v n) n) ≤
        C * (n : ℝ) ^ (-(1 / 2 : ℝ) + 2 * ε)) := by sorry

end SymBreakQGT
