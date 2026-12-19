-- Prove2me | Theorems.hex_11.hex_a5.Thm_UniformKIV_lemma_D_2
-- name    : UniformKIV.lemma_D_2
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:00.713413+00:00
-- url     : https://prove2.me/theorems/11a5d5d0-c336-576e-be32-27e90af6bf9e
-- title:
--   Covariance trace lower bound (corrected: bias, strong-instrument and small-λ hypotheses added)
-- statement:
--   For all fixed constants ($\kappa_x,\kappa_z,\bar\sigma,\underline\sigma,\alpha,\beta,r,W,c_m,\rho_x>1$, $0\le\bar\delta<1$) there are $c_1^*,c_2^*,\lambda_0>0$ such that for every model with the standing conditions and noise floor $E(\varepsilon^2\mid Z)\ge\underline\sigma^2$, Assumptions 1–2 with $\|w_0\|\le W$ and $r\mu^\beta\le\bar\delta\lambda^{1/2}$, Assumption D.1 with $c_1\le c_1^*$, $c_2\le c_2^*$, $\mu\le\lambda\le\lambda_0$ and Assumption 3: $\mathrm{tr}(\Sigma)\ge\frac12\underline\sigma^2\tilde m(\lambda,\mu)$.
--
--   Differences from the source:
--   - correction: Lemma D.2 hypotheses (Assumption D.1 and the noise floor only) → Assumptions 1–2 with r µ^β/λ^{1/2} ≤ δ̄ < 1 and ‖w0‖ ≤ W, Assumption 3 (m̃ ≥ c_m λ^{-ρx}, ρx > 1), µ ≤ λ and λ ≤ λ0 added; reason: the proof uses Lemmas C.4–C.5 (Assumptions 1–2), Assumption 3, and 'λ below a threshold depending only on the constants' (p. 47)
--   - reading: Assumption D.1 with c1, c2 > 0 (constants chosen appropriately, p. 46) → Assumption D.1 with c1 ≤ c1*, c2 ≤ c2* for thresholds c1*, c2* > 0 depending only on the fixed constants; reason: the proof needs c2 'chosen appropriately' and c1 small enough that w̄² ≤ C_σ (pp. 46, 50)
--   - encoding: local width σ(A, m) = (Σ_{s>m} ν_s(A))^{1/2}, tr(A) for a positive trace-class A → localWidth via Courant–Fischer eigenvalues and a real tsum; tr = posTrace = localWidthSq A 0; reason: agrees with Definition 3 for positive compact operators
--   - encoding: RKHSs H_x, H_z of kernels k_x, k_z with h(x) = ⟨h, k_x(x,·)⟩ → separable real Hilbert spaces H_x, H_z with measurable feature maps ψ, ϕ whose spans are dense; h(x) = ⟪h, ψ(x)⟫; reason: every RKHS is such a space with its canonical feature map, and only inner products of features enter the paper
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Lemma D.2, p. 45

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

/-- **Lemma D.2** (Covariance trace lower bound) — corrected. Lob, Singh and Vijaykumar, *Uniform
inference for kernel instrumental variable regression*, arXiv:2511.21603v3, Lemma D.2, p. 45
(PDF 45; proof pp. 45–47).

Suppose Assumption D.1 holds and `E(ε_i² | Z_i) ≥ σ̲²` a.s. Then `tr(Σ) ≥ ½ σ̲² m̃(λ,µ)`.

**Formalization Note.** Assumption D.1 is read with the constants "chosen appropriately", as the proof says (p. 46:
"this holds for `c2` chosen appropriately"; `c1` must make `w̄² ≤ C_σ`): there are thresholds
`c1*, c2* > 0`, depending only on the fixed constants, such that the result holds whenever D.1
holds with `c1 ≤ c1*`, `c2 ≤ c2*`. The proof also uses, without listing them, Lemmas C.4–C.5
(Assumptions 1 and 2 with the bias ratio `r µ^β/λ^{1/2} ≤ δ̄ < 1` and `‖T^{-α}h0‖ = ‖w0‖ ≤ W`),
the strong instrument Assumption 3 (`m̃ ≥ c_m λ^{-ρx}`, `ρx > 1`) and "all `λ` below a threshold
depending only on the constants" (p. 47); these are added hypotheses, with the threshold `λ0`
quantified like `c1*, c2*`. The standing restriction `µ ≤ λ` is a hypothesis. -/
theorem lemma_D_2 :
    ∀ (κx κz σbar σlow α β r W δbar cm ρx : ℝ), 0 ≤ δbar → δbar < 1 → 1 < ρx →
    ∃ c1s > (0 : ℝ), ∃ c2s > (0 : ℝ), ∃ lam0 > (0 : ℝ),
    ∀ {𝒵 : Type u₁} {𝒳 : Type u₂} {Hx : Type u₃} {Hz : Type u₄}
      [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
      [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
      [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
      [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
      [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
      (M : KIVModel 𝒵 𝒳 Hx Hz), Standing M κx κz σbar → NoiseFloor M σlow →
      ∀ w0 : Hx, SourceCond M α w0 → ‖w0‖ ≤ W → LinkCond M β r →
      ∀ (μ lam c1 c2 : ℝ), AssumptionD1 α μ lam c1 c2 → c1 ≤ c1s → c2 ≤ c2s →
        lam ≤ lam0 → μ ≤ lam → r * μ ^ β ≤ δbar * lam ^ ((1 : ℝ) / 2) →
        StrongInstrument M μ lam cm ρx →
        (1 / 2) * σlow ^ 2 * mtilde M μ lam ≤ posTrace (SigmaU M μ lam) := by sorry

end UniformKIV
