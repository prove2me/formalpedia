-- Prove2me | Theorems.hex_35.hex_61.Thm_UniformKIV_proposition_1_v2
-- name    : UniformKIV.proposition_1_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:31:42.818571+00:00
-- url     : https://prove2.me/theorems/356113cd-fe6a-50b1-8611-557aea249bc9
-- title:
--   Bias upper bound (corrected: well-specified first stage)
-- statement:
--   Under the standing conditions, Assumptions 1 ($h_0=T^\alpha w_0$) and 2, a well-specified first stage (for every $h\in H_x$ there is $g\in H_z$ with $E\{h(X)\mid Z\}=g(Z)$ almost surely), $0<\mu\le\lambda\le1$ and $\mu^\beta r<\lambda^{1/2}$, for every $n$:
--   $n^{1/2}\|h_{\mu,\lambda}-h_0\|\le n^{1/2}\|h_{0,\lambda}-h_0\|/(1-C_\beta r\mu^\beta/\lambda^{1/2})\le n^{1/2}C_\alpha\lambda^\alpha\|w_0\|/(1-C_\beta r\mu^\beta/\lambda^{1/2})$, with $C_\nu=(1-\nu)^{1-\nu}\nu^\nu$.
--
--   Differences from the source:
--   - encoding: ‖T^{-α} h0‖ → ‖w0‖ for any w0 with h0 = T^α w0; reason: T need not be injective; the bound holds for every representer
--   - reading: the maintained conditions of Section 2.1 and the standing restriction µ ≤ λ ≤ 1 (p. 12) → hypotheses Standing M κx κz σ̄ (bounded measurable features, dense spans, |ε| ≤ σ̄, E(ε|Z) = 0) and µ ≤ λ ≤ 1; reason: the paper imposes these throughout (pp. 5–6, 12)
--   - encoding: RKHSs H_x, H_z of kernels k_x, k_z with h(x) = ⟨h, k_x(x,·)⟩ → separable real Hilbert spaces H_x, H_z with measurable feature maps ψ, ϕ whose spans are dense; h(x) = ⟪h, ψ(x)⟫; reason: every RKHS is such a space with its canonical feature map, and only inner products of features enter the paper
--   - added hypothesis (implicit in the source): none → well-specified first stage: for every $h\in H_x$ there is $g\in H_z$ with $E\{h(X)\mid Z\}=g(Z)$ a.s. (`hWS`); reason: the paper defines $T=S^*S_z^{-1}S$ and identifies $S_z^{-1}S$ with the conditional expectation $h\mapsto E\{h(X)\mid Z=\cdot\}$ (footnote 1, p. 6; p. 11: for $\beta=1/2$, $g=E[h(X)\mid Z]\in H_z$). This mission defines $T$ by $\langle f,Tf\rangle=E[E\{f(X)\mid Z\}^2]$, which agrees with $S^*S_z^{-1}S$ only under this condition (given Assumption 2 the two are equivalent). So this is a gap of the first formalization, not a change to the paper's intended statement; the paper's remark that $S^*S_z^{-1}S$ "can be shown to satisfy" that identity is what needs the condition. Counterexample without it: a point mass at $Z=0$ with $\phi(0)=0$, $\psi\equiv1$, $h_0=1$, $\alpha=0$, $r=0$, $\mu=\lambda=1$ gives $T=I$, $S=0$, $h_{\mu,\lambda}=0$, $h_{0,\lambda}=1/2$ and the first inequality reads $1\le1/2$
--
--   **Formalization Note.** This statement supersedes `UniformKIV.proposition_1`, which was disproved by a model whose first stage is not well specified ($\phi(Z)=0$ almost surely while $E\{\psi(X)\mid Z\}\neq0$). The only change is the added hypothesis `hWS`. The statement is open.
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Proposition 1, p. 17

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace UniformKIV

/-- **Proposition 1** (Bias upper bound). Lob, Singh and Vijaykumar, *Uniform inference for kernel
instrumental variable regression*, arXiv:2511.21603v3, Proposition 1, p. 17 (PDF 17).

Under Assumptions 1 and 2 and `µ^β r < λ^{1/2}`:
`n^{1/2}‖h_{µ,λ} - h0‖ ≤ B = n^{1/2}‖h_{0,λ} - h0‖/(1 - C_β r µ^β/λ^{1/2})
≤ n^{1/2} C_α λ^α ‖T^{-α}h0‖/(1 - C_β r µ^β/λ^{1/2})`.

**Formalization Note.** Assumption 1 is `h0 = T^α w0` (`SourceCond`) and `‖T^{-α} h0‖` is `‖w0‖`
(any representing `w0`); Assumption 2 is `LinkCond`. `C_ν = (1-ν)^{1-ν}ν^ν` (`specConst`,
Appendix C). The standing restriction `µ ≤ λ ≤ 1` (p. 12) and the maintained conditions of
Section 2.1 are hypotheses; `n` is any natural number. `B` is the middle expression.

**Added hypothesis (`hWS`, well-specified first stage).** For every `f ∈ H_x` the conditional
expectation `E{f(X) | Z}` is a function `u(Z)` with `u ∈ H_z`. The paper defines `T = S* S_z^{-1} S`
and reads `S_z^{-1} S` as the conditional expectation `h ↦ E{h(X) | Z = ·}` (footnote 1, p. 6; the
remark after Assumption 2, p. 11: for `β = 1/2`, `g = E[h(X)|Z] ∈ H_z`). The mission's `T` is the
second moment of the conditional mean `E[ψ(X) | Z]`, which equals `S* S_z^{-1} S` exactly when this
holds (given Assumption 2); otherwise `T` can see directions that `S` annihilates, while
`h_{µ,λ}` and the estimator are built from `S` and `S_z` only. Counterexample without it: a point mass at `Z = 0` with `ϕ(0) = 0`, `ψ ≡ 1`, `h0 = 1`,
`α = 0`, `r = 0`, `µ = λ = 1`: `T = I`, `S = 0`, `h_{µ,λ} = 0`, `h_{0,λ} = 1/2`, and the first inequality reads `1 ≤ 1/2`.
Supersedes `UniformKIV.proposition_1`. -/
theorem proposition_1_v2 {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (hWS : ∀ f : Hx, ∃ u : Hz, condExp zSigma M.P (fun o => ⟪f, M.ψ o.2.1⟫_ℝ) =ᵐ[M.P]
      fun o => ⟪u, M.ϕ o.1⟫_ℝ)
    (μ lam : ℝ) (hμ : 0 < μ) (hμlam : μ ≤ lam) (hlam1 : lam ≤ 1)
    (hreg : μ ^ β * r < lam ^ ((1 : ℝ) / 2)) (n : ℕ) :
    Real.sqrt n * ‖hml M μ lam - M.h0‖ ≤
        Real.sqrt n * ‖h0l M lam - M.h0‖ / (1 - specConst β * r * μ ^ β / lam ^ ((1 : ℝ) / 2)) ∧
      Real.sqrt n * ‖h0l M lam - M.h0‖ / (1 - specConst β * r * μ ^ β / lam ^ ((1 : ℝ) / 2)) ≤
        Real.sqrt n * (specConst α * lam ^ α * ‖w0‖) /
          (1 - specConst β * r * μ ^ β / lam ^ ((1 : ℝ) / 2)) := by sorry

end UniformKIV
