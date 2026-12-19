-- Prove2me | Theorems.hex_2c.hex_c4.Thm_UniformKIV_theorem_F_1
-- name    : UniformKIV.theorem_F_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:10.576569+00:00
-- url     : https://prove2.me/theorems/2cc4e14e-60ac-53a0-9486-b46302154aee
-- title:
--   Feasible bootstrap
-- statement:
--   For every model with the standing conditions, $0<\mu\le\lambda\le1$, $\eta\in(0,1)$, $n\ge\max\{N_{\delta_z},3N_\delta\}$, $\delta_B=3\delta\le1/2$ and $\delta_z\le1/2$: with probability at least $1-15\eta$ under the joint law of the sample and the independent multipliers,
--   $\|B-Z_B\|\le C_\eta[A/\lambda+B/(\lambda\sqrt\mu)+C/\sqrt{\lambda\mu}+D/(\sqrt\lambda\,\mu)]$ with $A,B,C,D$ as printed (all symbols at the same $\eta$).
--
--   Differences from the source:
--   - reading: κ (undefined) and δz → κ = κx κz; δz in the '+' form of Lemma E.5; reason: the paper never defines κ; E.5 states the '+' version
--   - reading: the maintained conditions of Section 2.1 and the standing restriction µ ≤ λ ≤ 1 (p. 12) → hypotheses Standing M κx κz σ̄ (bounded measurable features, dense spans, |ε| ≤ σ̄, E(ε|Z) = 0) and µ ≤ λ ≤ 1; reason: the paper imposes these throughout (pp. 5–6, 12)
--   - encoding: i.i.d. sample (Z_i, X_i, Y_i), i = 1..n → a sample D : Fin n → 𝒵 × 𝒳 × ℝ with the product law sampleLaw M n = P^{⊗n}; reason: standard encoding of an i.i.d. sample
--   - encoding: RKHSs H_x, H_z of kernels k_x, k_z with h(x) = ⟨h, k_x(x,·)⟩ → separable real Hilbert spaces H_x, H_z with measurable feature maps ψ, ϕ whose spans are dense; h(x) = ⟪h, ψ(x)⟫; reason: every RKHS is such a space with its canonical feature map, and only inner products of features enter the paper
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Theorem F.1, p. 86

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace UniformKIV

/-- **Theorem F.1** (Feasible bootstrap). Lob, Singh and Vijaykumar, *Uniform inference for kernel
instrumental variable regression*, arXiv:2511.21603v3, Theorem F.1, pp. 86–87 (PDF 86–87).

Suppose `n ≥ max{N_δz, 3N_δ}` such that `δ_B = 3δ ≤ 1/2` and `δz ∈ [0,1/2]`. Then with probability
`1 - 15η`, `‖B - Z_B‖ ≤ C_η [A/λ + B/(λ√µ) + C/√(λµ) + D/(√λ µ)]` with `A, B, C, D` as printed.

**Formalization Note.** The bound is `boundF1`, every symbol defined as on PDF 51–87 (`δ` of
Lemma E.10, `δz` of Lemma E.5, `γ̃1, γ̃2` of Lemma E.3, `γ′, γ″` of Lemmas F.5–F.6, `δ′_z` of
Lemma F.7, `δ′_µ, …, δ⁗_µ` of Lemma F.8, `Δ_h, Δ_{h_{µ,λ}}` of Lemma F.9, `C_η` of the proof,
`κ = κx κz`), all with the same `η`. The probability is under the joint law of the i.i.d. sample
and the independent multipliers `h_ij`; `η ∈ (0,1)`; the standing conditions and `µ ≤ λ ≤ 1`
are hypotheses. No constant is hidden. -/
theorem theorem_F_1 {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (n : ℕ) (μ lam η : ℝ) (hμ : 0 < μ) (hμlam : μ ≤ lam) (hlam1 : lam ≤ 1)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hn : max (Ndeltaz M κz μ η) (3 * Ndelta M κx κz μ lam η) ≤ (n : ℝ))
    (hδB : 3 * deltaOp M κx κz n μ lam η ≤ 1 / 2) (hδz : deltaZ M κz n μ η ≤ 1 / 2) :
    1 - 15 * η ≤ (((sampleLaw M n).prod (multLaw n))
      {p | ‖bootB M n p.1 μ lam p.2 - ZB M n p.1 μ lam p.2‖ ≤
        boundF1 M κx κz σbar n p.1 μ lam η}).toReal := by sorry

end UniformKIV
