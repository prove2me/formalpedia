-- Prove2me | Theorems.hex_1b.hex_7e.Thm_SymBreakQGT_lemma_B_3
-- name    : SymBreakQGT.lemma_B_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:14.521923+00:00
-- url     : https://prove2.me/theorems/1b7eb2df-efec-5878-a8a0-71d496c566b2
-- title:
--   Lemma B.3 — lower bound on ‖∂_zρ_n‖²_{f_q,ρ_n} for a family near its i.i.d. extension
-- statement:
--   **Lemma B.3** (arXiv:2609.11926v3, SM pp. 12-13). Fix `q ∈ (0, 1)`, a smooth `p`-parameter family
--   of states `σ_θ` on an open `Θ ⊆ ℝ^p`, `θ₀ ∈ Θ`, `σ = σ_{θ₀}`, `L_i = (𝕁^{f_q}_σ)⁺ ∂_iσ` (B.34),
--   `σ_n = σ^{⊗n}`, `∂_iσ_n = ∂_{θ_i} σ_θ^{⊗n}|_{θ₀}` (B.35), and a smooth state family `ρ_{n,θ}` on
--   `H^{⊗n}` with `ρ_n = ρ_{n,θ₀}` (B.36). For `z ∈ ℂ^p` put `∂_zσ = Σ z_i ∂_iσ`, `L_z = Σ z_i L_i`,
--   `∂_zσ_n`, `∂_zρ_n` (B.37). Then for each `n` and every `x > 0`,
--   `‖∂_zρ_n‖²_{f_q,ρ_n} ≥ n‖∂_zσ‖²_{f_q,σ} − n (20(R + 1)²‖L_z‖⁴/x² + 8R²ε_n x² + d_{n,x,z})` (B.38),
--   with `ε_n = ½‖ρ_n − σ^{⊗n}‖₁` (B.39), `d_{n,x,z} = (2/n)|Re Tr(C†_{n,x,z}(∂_zρ_n − ∂_zσ_n))|`,
--   `C_{n,x,z} = τ_{n,x}((L_z^{[n]} + L_z^{[n]†})/2) + i τ_{n,x}((L_z^{[n]} − L_z^{[n]†})/(2i))` (B.40);
--   `‖·‖` is the operator norm.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H, H′ and states on them → ℂ^d, ℂ^{d′} for finite types d, d′; states are PSD trace-one matrices; reason: every finite-dimensional Hilbert space is unitarily ℂ^d
--   - encoding: Moore–Penrose quadratic form (A.9)-(A.10) in an eigenbasis of ρ → fqForm in Mathlib's eigenvector basis; reason: the value ⟨A, (J^{f_q}_ρ)⁺B⟩ does not depend on the basis
--   - encoding: smooth families on an open Θ and "for each n" → ContDiffOn ℝ ∞ on open Θ, tangents by fderiv, n > 0; reason: literal
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Lemma B.3, SM p. 12 (PDF 22)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT
import Definitions.hex_03.hex_d7.Def_SymBreakQGT_Cutoff

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Lemma B.3** (arXiv:2609.11926v3, SM pp. 12-13). Fix `q ∈ (0, 1)`, a smooth `p`-parameter family
of states `σ_θ` on an open `Θ ⊆ ℝ^p`, `θ₀ ∈ Θ`, `σ = σ_{θ₀}`, `L_i = (𝕁^{f_q}_σ)⁺ ∂_iσ` (B.34),
`σ_n = σ^{⊗n}`, `∂_iσ_n = ∂_{θ_i} σ_θ^{⊗n}|_{θ₀}` (B.35), and a smooth state family `ρ_{n,θ}` on
`H^{⊗n}` with `ρ_n = ρ_{n,θ₀}` (B.36). For `z ∈ ℂ^p` put `∂_zσ = Σ z_i ∂_iσ`, `L_z = Σ z_i L_i`,
`∂_zσ_n`, `∂_zρ_n` (B.37). Then for each `n` and every `x > 0`,
`‖∂_zρ_n‖²_{f_q,ρ_n} ≥ n‖∂_zσ‖²_{f_q,σ} − n (20(R + 1)²‖L_z‖⁴/x² + 8R²ε_n x² + d_{n,x,z})` (B.38),
with `ε_n = ½‖ρ_n − σ^{⊗n}‖₁` (B.39), `d_{n,x,z} = (2/n)|Re Tr(C†_{n,x,z}(∂_zρ_n − ∂_zσ_n))|`,
`C_{n,x,z} = τ_{n,x}((L_z^{[n]} + L_z^{[n]†})/2) + i τ_{n,x}((L_z^{[n]} − L_z^{[n]†})/(2i))` (B.40);
`‖·‖` is the operator norm. -/
theorem lemma_B_3 {d : Type} [Fintype d] [DecidableEq d] {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (η : ℝ → ℝ) (R : ℝ) (hη : IsCutoff η R)
    (Θ : Set (ι → ℝ)) (hΘ : IsOpen Θ) (θ₀ : ι → ℝ) (hθ₀ : θ₀ ∈ Θ)
    (σθ : (ι → ℝ) → Matrix d d ℂ)
    (hσsmooth : ContDiffOn ℝ ∞ (fun θ (i j : d) => σθ θ i j) Θ)
    (hσstate : ∀ θ ∈ Θ, IsState (σθ θ))
    (n : ℕ) (hn : 0 < n) (ρθ : (ι → ℝ) → Matrix (Fin n → d) (Fin n → d) ℂ)
    (hρsmooth : ContDiffOn ℝ ∞ (fun θ (i j : Fin n → d) => ρθ θ i j) Θ)
    (hρstate : ∀ θ ∈ Θ, IsState (ρθ θ))
    (z : ι → ℂ) (x : ℝ) (hx : 0 < x) :
    let σ := σθ θ₀
    let ρn := ρθ θ₀
    let dzσ : Matrix d d ℂ := ∑ i, z i • familyTangent σθ θ₀ i
    let Lz : Matrix d d ℂ := ∑ i, z i • JfqPinv q σ (familyTangent σθ θ₀ i)
    let dzσn : Matrix (Fin n → d) (Fin n → d) ℂ :=
      ∑ i, z i • familyTangent (fun θ => ShadowTomography.UpperBound.tensorPow (σθ θ) n) θ₀ i
    let dzρn : Matrix (Fin n → d) (Fin n → d) ℂ := ∑ i, z i • familyTangent ρθ θ₀ i
    let εn : ℝ := traceNorm (ρn - ShadowTomography.UpperBound.tensorPow σ n) / 2
    let Ln := siteSum Lz n
    let Cnxz : Matrix (Fin n → d) (Fin n → d) ℂ :=
      hermFun (tauCut η n x) ((1 / 2 : ℂ) • (Ln + Lnᴴ)) +
        Complex.I • hermFun (tauCut η n x) ((1 / (2 * Complex.I)) • (Ln - Lnᴴ))
    let dnxz : ℝ := 2 / n * |((Cnxzᴴ * (dzρn - dzσn)).trace).re|
    (fqForm q ρn dzρn dzρn).re ≥
      n * (fqForm q σ dzσ dzσ).re -
        n * (20 * (R + 1) ^ 2 * opNorm Lz ^ 4 / x ^ 2 + 8 * R ^ 2 * εn * x ^ 2 + dnxz) := by sorry

end SymBreakQGT
