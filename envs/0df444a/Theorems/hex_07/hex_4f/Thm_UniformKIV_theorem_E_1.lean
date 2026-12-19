-- Prove2me | Theorems.hex_07.hex_4f.Thm_UniformKIV_theorem_E_1
-- name    : UniformKIV.theorem_E_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:25:59.969263+00:00
-- url     : https://prove2.me/theorems/074f8c46-1dcd-58a8-bed3-b26a18e1b592
-- title:
--   Bahadur representation
-- statement:
--   There is $C>0$ depending only on $\kappa_x,\kappa_z,\bar\sigma$ such that for every model with the standing conditions, $0<\mu\le\lambda\le1$, $0<\eta<1/5$ and $n\ge\max\{N_{\delta_z},N_\delta\}$: with probability at least $1-5\eta$ under the i.i.d. sample law there is $u\in H_x$ with $\hat h-h_{\mu,\lambda}=E_n[U]+u$ and $\|u\|\le C\{V(n,\mu,\lambda,\eta)+B(n,\mu,\lambda,\eta,h_0)\}$.
--
--   Differences from the source:
--   - reading: ≲ (inequality up to a suppressed constant) → ≤ C · with one C > 0 quantified before the model, depending only on the fixed constants; reason: the proofs suppress only constants depending on the fixed constants; trap 8 order
--   - reading: the maintained conditions of Section 2.1 and the standing restriction µ ≤ λ ≤ 1 (p. 12) → hypotheses Standing M κx κz σ̄ (bounded measurable features, dense spans, |ε| ≤ σ̄, E(ε|Z) = 0) and µ ≤ λ ≤ 1; reason: the paper imposes these throughout (pp. 5–6, 12)
--   - encoding: i.i.d. sample (Z_i, X_i, Y_i), i = 1..n → a sample D : Fin n → 𝒵 × 𝒳 × ℝ with the product law sampleLaw M n = P^{⊗n}; reason: standard encoding of an i.i.d. sample
--   - encoding: RKHSs H_x, H_z of kernels k_x, k_z with h(x) = ⟨h, k_x(x,·)⟩ → separable real Hilbert spaces H_x, H_z with measurable feature maps ψ, ϕ whose spans are dense; h(x) = ⟪h, ψ(x)⟫; reason: every RKHS is such a space with its canonical feature map, and only inner products of features enter the paper
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Theorem E.1, p. 68

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace UniformKIV

universe u₁ u₂ u₃ u₄

/-- **Theorem E.1** (Bahadur representation). Lob, Singh and Vijaykumar, *Uniform inference for
kernel instrumental variable regression*, arXiv:2511.21603v3, Theorem E.1, p. 68 (PDF 68).

Let `0 < η < 1/5` and `n ≥ max{N_δz, N_δ}`. Then with probability at least `1 - 5η` there is
`u ∈ H_x` with `ĥ - h_{µ,λ} = E_n[U] + u` and `‖u‖ ≲ V(n,µ,λ,η) + B(n,µ,λ,η,h0)`.

**Formalization Note.** `≲` is `≤ C ·` with `C > 0` chosen before the model, depending only on
`κx, κz, σ̄` (the constants suppressed in the proof, p. 69); `V` is `Vrate`, the paper's
`B(n,µ,λ,η,h0)` is `BrateE1` (renamed: it is neither the bootstrap `B` nor the bias bound `B`).
`E_n[U] = (1/n) Σ_i U(D_i)`. Probability is under the i.i.d. sample law; the standing conditions
and `µ ≤ λ ≤ 1` (p. 12) are hypotheses. -/
theorem theorem_E_1 :
    ∀ (κx κz σbar : ℝ), ∃ C > (0 : ℝ),
    ∀ {𝒵 : Type u₁} {𝒳 : Type u₂} {Hx : Type u₃} {Hz : Type u₄}
      [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
      [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
      [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
      [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
      [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
      (M : KIVModel 𝒵 𝒳 Hx Hz), Standing M κx κz σbar →
      ∀ (n : ℕ) (μ lam η : ℝ), 0 < μ → μ ≤ lam → lam ≤ 1 → 0 < η → η < 1 / 5 →
        max (Ndeltaz M κz μ η) (Ndelta M κx κz μ lam η) ≤ (n : ℝ) →
        1 - 5 * η ≤ (sampleLaw M n {D | ∃ u : Hx,
          hHat M n D μ lam - hml M μ lam = (n : ℝ)⁻¹ • ∑ i, U M μ lam (D i) + u ∧
            ‖u‖ ≤ C * (Vrate M n μ lam η + BrateE1 M n μ lam η)}).toReal := by sorry

end UniformKIV
