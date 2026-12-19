-- Prove2me | Theorems.hex_01.hex_ae.Thm_UniformKIV_corollary_D_1
-- name    : UniformKIV.corollary_D_1
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:10.410686+00:00
-- url     : https://prove2.me/theorems/01aec801-e742-5490-8758-671d29fc2189
-- title:
--   Simplified bound for ‖U_i‖ (corrected: K_α‖T^{-α}h0‖ read as K̃_α‖T^{-α}h0‖)
-- statement:
--   Assume the standing conditions, Assumptions 1–2, $0<\mu\le\lambda\le1$ and $r\mu^\beta\le c_\delta\lambda^{1/2}$ with $0\le c_\delta<1$.
--   (i) If $\lambda=\mu^\iota$ with $\iota>0$, $\iota\ge1/(2\alpha+1)$ when $\alpha\le1/2$ and $\iota\ge1/2$ when $\alpha>1/2$, then $\|U_i\|\le a$ a.s. and $a\le\tilde M/\sqrt{\mu\lambda}$ with $\tilde M=\frac12\{(2\kappa C_\alpha+4\kappa\tilde K_\alpha+2\kappa_z^2\tilde K_\alpha)\|w_0\|/(1-c_\delta)+\bar\sigma\kappa_z\}$.
--   (ii) If $\mu=\lambda/C$ with $C\ge1$, then $\|U_i\|\le a$ a.s. and $a\le\tilde M/\sqrt{\mu\lambda}$ with $\tilde M=\frac12\{(2\kappa C_\alpha+4\kappa\tilde K_\alpha+2\kappa_z^2\tilde K_\alpha C^{1/2})\|w_0\|/(1-c_\delta)+\bar\sigma\kappa_z\}$.
--   Here $a$ is Lemma D.6's bound and $\kappa=\kappa_x\kappa_z$.
--
--   Differences from the source:
--   - correction: K_α ‖T^{-α}h0‖ in M̃ → K̃_α ‖w0‖, where K_α = K̃_α ‖w0‖ (proof of Lemma D.2, p. 46); reason: K_α already contains ‖T^{-α}h0‖; the printed product is quadratic in ‖w0‖ while a scales linearly under (h0, ε) → t(h0, ε)
--   - reading: ι set according to Lemma D.7; constant c_δ → ι ≥ 1/(2α+1) for α ≤ 1/2, ι ≥ 1/2 for α > 1/2; r µ^β/λ^{1/2} ≤ c_δ < 1 under Assumptions 1–2; reason: Lemma D.7's choice; c_δ bounds the bias ratio of Lemmas C.4–C.5
--   - reading: κ (undefined) → κ = κx κz; reason: the only product of the two kernel bounds that makes the paper's bounds dimensionally consistent
--   - reading: the maintained conditions of Section 2.1 and the standing restriction µ ≤ λ ≤ 1 (p. 12) → hypotheses Standing M κx κz σ̄ (bounded measurable features, dense spans, |ε| ≤ σ̄, E(ε|Z) = 0) and µ ≤ λ ≤ 1; reason: the paper imposes these throughout (pp. 5–6, 12)
--   - encoding: RKHSs H_x, H_z of kernels k_x, k_z with h(x) = ⟨h, k_x(x,·)⟩ → separable real Hilbert spaces H_x, H_z with measurable feature maps ψ, ϕ whose spans are dense; h(x) = ⟪h, ψ(x)⟫; reason: every RKHS is such a space with its canonical feature map, and only inner products of features enter the paper
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Corollary D.1, p. 54

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace UniformKIV

/-- **Corollary D.1** (Simplified bound for `‖U_i‖`) — corrected. Lob, Singh and Vijaykumar,
*Uniform inference for kernel instrumental variable regression*, arXiv:2511.21603v3,
Corollary D.1, pp. 54–55 (PDF 54–55).

Suppose either `λ = µ^ι` or `µ = λ/C` with `C ≥ 1`. If `ι` is set according to Lemma D.7, then
`‖U_i‖ ≤ a` with `a ≤ M̃/√(µλ)`, where `M̃ = ½{(2κC_α + 4κK_α + 2κz²K_α)/(1-c_δ) ‖T^{-α}h0‖ + σ̄κz}`
for `λ = µ^ι` and `M̃ = ½{(2κC_α + 4κK_α + 2κz²K_α C^{1/2})/(1-c_δ) ‖T^{-α}h0‖ + σ̄κz}` for
`λ/C = µ`.

**Formalization Note.** `a` is Lemma D.6's bound (`aD6`), `‖U_i‖ ≤ a` holds almost surely.
Lemma D.7's choice of `ι` is `ι ≥ 1/(2α+1)` for `α ∈ [0,1/2]` and `ι ≥ 1/2` for `α ∈ (1/2,1]`.
`1 - c_δ` lower-bounds the bias denominator: `r µ^β/λ^{1/2} ≤ c_δ < 1` (Lemmas C.4, C.5 need
Assumptions 1 and 2, which are hypotheses). `κ = κx κz`. Correction: `K_α` (Lemma C.5) already
contains the factor `‖T^{-α}h0‖`; the product `K_α ‖T^{-α}h0‖` is read as `K̃_α ‖T^{-α}h0‖` with the
coefficient `K̃_α` (`KtildeAlpha`), the notation of the proof of Lemma D.2 (`K_α = K̃_α‖w0‖`, p. 46).
The standing restriction `µ ≤ λ ≤ 1` is a hypothesis. -/
theorem corollary_D_1 {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (cδ : ℝ) (hcδ0 : 0 ≤ cδ) (hcδ1 : cδ < 1)
    (μ lam : ℝ) (hμ : 0 < μ) (hμlam : μ ≤ lam) (hlam1 : lam ≤ 1)
    (hδ : r * μ ^ β ≤ cδ * lam ^ ((1 : ℝ) / 2)) :
    (∀ ι : ℝ, 0 < ι → lam = μ ^ ι → (α ≤ 1 / 2 → 1 / (2 * α + 1) ≤ ι) → (1 / 2 < α → 1 / 2 ≤ ι) →
        (∀ᵐ o ∂M.P, ‖U M μ lam o‖ ≤ aD6 M κx κz σbar μ lam) ∧
          aD6 M κx κz σbar μ lam ≤ MtildeIota κx κz σbar α cδ ‖w0‖ / Real.sqrt (μ * lam)) ∧
      (∀ C : ℝ, 1 ≤ C → μ = lam / C →
        (∀ᵐ o ∂M.P, ‖U M μ lam o‖ ≤ aD6 M κx κz σbar μ lam) ∧
          aD6 M κx κz σbar μ lam ≤ MtildeC κx κz σbar α cδ ‖w0‖ C / Real.sqrt (μ * lam)) := by sorry

end UniformKIV
