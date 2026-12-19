-- Prove2me | Theorems.hex_2a.hex_d9.Thm_UniformKIV_lemma_D_4
-- name    : UniformKIV.lemma_D_4
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:10.041798+00:00
-- url     : https://prove2.me/theorems/2ad9f4a1-3566-5039-8d46-a5626f564ab9
-- title:
--   Local width upper bound (corrected: bias hypotheses added)
-- statement:
--   For all fixed constants there are $c_1^*,c_2^*>0$ such that for every model with the standing conditions, Assumptions 1–2 with $\|w_0\|\le W$ and $r\mu^\beta\le\bar\delta\lambda^{1/2}$ ($0\le\bar\delta<1$), Assumption D.1 with $c_1\le c_1^*$, $c_2\le c_2^*$, $\mu\le\lambda$, and Assumption 3 ($\tilde m\ge c_m\lambda^{-\rho_x}$, $\rho_x\in[1,2]$):
--   $\sigma(\Sigma,0)\le\bar\sigma(C_{tr}\tilde m(\lambda,\mu))^{1/2}$ with $C_{tr}=4+c_2\kappa_x^2/(c_m\kappa_z^2)$, and $\sigma(\Sigma,m)\le(2\bar\sigma/\lambda)\sigma(S_x,m)$ for every integer $m\ge1$.
--
--   Differences from the source:
--   - correction: Lemma D.4 hypotheses (Assumptions D.1 and 3) → Assumptions 1–2 with r µ^β/λ^{1/2} ≤ δ̄ < 1 and ‖w0‖ ≤ W added; reason: the proof bounds ū, w̄ by Lemmas C.4–C.5, which need them
--   - reading: Assumption D.1 with c1, c2 > 0 (constants chosen appropriately, p. 46) → Assumption D.1 with c1 ≤ c1*, c2 ≤ c2* for thresholds c1*, c2* > 0 depending only on the fixed constants; reason: the proof needs c2 'chosen appropriately' and c1 small enough that w̄² ≤ C_σ (pp. 46, 50)
--   - encoding: local width σ(A, m) = (Σ_{s>m} ν_s(A))^{1/2}, tr(A) for a positive trace-class A → localWidth via Courant–Fischer eigenvalues and a real tsum; tr = posTrace = localWidthSq A 0; reason: agrees with Definition 3 for positive compact operators
--   - encoding: RKHSs H_x, H_z of kernels k_x, k_z with h(x) = ⟨h, k_x(x,·)⟩ → separable real Hilbert spaces H_x, H_z with measurable feature maps ψ, ϕ whose spans are dense; h(x) = ⟪h, ψ(x)⟫; reason: every RKHS is such a space with its canonical feature map, and only inner products of features enter the paper
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Lemma D.4, p. 49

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

/-- **Lemma D.4** (Local width upper bound) — corrected. Lob, Singh and Vijaykumar, *Uniform
inference for kernel instrumental variable regression*, arXiv:2511.21603v3, Lemma D.4, p. 49
(PDF 49; proof pp. 49–51).

Suppose Assumptions D.1 and 3 hold. For `m = 0`, `σ(Σ, 0) ≤ σ̄ (C_tr m̃(λ,µ))^{1/2}` with
`C_tr = 4 + c2κx²/(c_m κz²)`; for all integers `m ≥ 1`, `σ(Σ, m) ≤ (2σ̄/λ) σ(S_x, m)`.

**Formalization Note.** Assumption D.1 is read with the constants "chosen appropriately", as the proof says (p. 46:
"this holds for `c2` chosen appropriately"; `c1` must make `w̄² ≤ C_σ`): there are thresholds
`c1*, c2* > 0`, depending only on the fixed constants, such that the result holds whenever D.1
holds with `c1 ≤ c1*`, `c2 ≤ c2*`. (the proof needs `ū² ≤ w̄²` and `12 w̄² ≤ 2σ̄²`,
p. 50). The bounds on `ū`, `w̄` come from Lemmas C.4–C.5, so Assumptions 1 and 2 with bias ratio
`r µ^β/λ^{1/2} ≤ δ̄ < 1` and `‖T^{-α}h0‖ = ‖w0‖ ≤ W` are added hypotheses. Assumption 3 has the
explicit constant `c_m` and `ρx ∈ [1,2]` as printed; `µ ≤ λ` is the standing restriction. -/
theorem lemma_D_4 :
    ∀ (κx κz σbar α β r W δbar : ℝ), 0 ≤ δbar → δbar < 1 →
    ∃ c1s > (0 : ℝ), ∃ c2s > (0 : ℝ),
    ∀ {𝒵 : Type u₁} {𝒳 : Type u₂} {Hx : Type u₃} {Hz : Type u₄}
      [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
      [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
      [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
      [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
      [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
      (M : KIVModel 𝒵 𝒳 Hx Hz), Standing M κx κz σbar →
      ∀ w0 : Hx, SourceCond M α w0 → ‖w0‖ ≤ W → LinkCond M β r →
      ∀ (μ lam c1 c2 cm ρx : ℝ), AssumptionD1 α μ lam c1 c2 → c1 ≤ c1s → c2 ≤ c2s →
        μ ≤ lam → r * μ ^ β ≤ δbar * lam ^ ((1 : ℝ) / 2) →
        1 ≤ ρx → ρx ≤ 2 → StrongInstrument M μ lam cm ρx →
        localWidth (SigmaU M μ lam) 0 ≤
            σbar * Real.sqrt ((4 + c2 * κx ^ 2 / (cm * κz ^ 2)) * mtilde M μ lam) ∧
          ∀ m : ℕ, 1 ≤ m →
            localWidth (SigmaU M μ lam) m ≤ (2 * σbar / lam) * localWidth (Sx M) m := by sorry

end UniformKIV
