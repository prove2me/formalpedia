-- Prove2me | Theorems.hex_39.hex_62.Thm_UniformKIV_corollary_1
-- name    : UniformKIV.corollary_1
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:27:09.39167+00:00
-- url     : https://prove2.me/theorems/39626b65-3584-5916-beae-698bd280ebea
-- title:
--   Uniform confidence band (corrected: noise floor and bias condition added)
-- statement:
--   Assume the standing conditions, the noise floor $E(\varepsilon^2\mid Z)\ge\underline\sigma^2>0$, Assumptions 1 ($h_0=T^\alpha w_0$) and 2, polynomial decay of $S_x$ and $S_z$, and regularization sequences $\lambda_n=\mu_n^\iota$ with $\iota\in(0,1]$ (so $0<\mu_n\le\lambda_n<1$ under D.1), Assumption 3 with one $c_m$, Assumption D.1 with fixed $c_1,c_2$, $\mu_n^\beta r<\lambda_n^{1/2}$ for all large $n$, Table 2 (for some $\varepsilon,K>0$ and all $n\ge1$: $n^{1+\varepsilon}\le K\lambda_n^{-(\rho_x+2\alpha)}$ and each of the eight rate terms is $\le Kn^{1-\varepsilon}$) and Table 3 (eight strict inequalities in $\alpha,\rho_x,\rho_z,\iota$). Let $\chi\in(0,1)$ and $\hat t_\chi$ the upper $\chi$-quantile of the conditional law of $\|B\|$ given the data.
--   Then there are $C$ and $N$ such that for all $n\ge N$ the band $\hat C_{1-\chi}(x)=[\hat h(x)\pm\hat t_\chi n^{-1/2}\kappa_x\{1+1/\log n\}]$ of Algorithm 2 is $C/n$-valid: $P\{h_0(x)\in\hat C_{1-\chi}(x)\text{ for all }x\}\ge1-\chi-C/n$.
--
--   Differences from the source:
--   - correction: Corollary 1 hypotheses (assumptions of Theorem 1) → noise floor E(ε²|Z) ≥ σ̲² > 0 a.s. (NoiseFloor) added; reason: the corollary follows from Theorem 1's validity argument, whose variance lower bound L is Proposition 2, which assumes it (no counterexample to the corollary's validity without it is known)
--   - correction: Corollary 1 hypotheses (Appendix I.2.1: µ^β r < λ^{1/2} follows from β ≥ 1/2 ≥ ι/2) → µ_n^β r < λ_n^{1/2} for all n ≥ some N₀ added; reason: the paper calls it the maintained regularization condition and the bias step (Proposition 1) needs it, but the claimed implication fails for ι = 1, β = 1/2, r ≥ 1; as λ_n → 0 under Table 2 it holds eventually in every other case, so only that case is excluded
--   - reading: λ ≥ µ according to Table 2 (e.g. λ = µ); Table 3; O(1/n)-valid, {2/log n, O(1/n)}-sharp → sequences λ_n = µ_n^ι, ι ∈ (0,1], 0 < µ_n ≤ λ_n ≤ 1; Table 2 as polynomial gaps (n^{1+ε} ≤ K f, g ≤ K n^{1-ε}) with one ε, K; Table 3 inequalities as hypotheses; O(1/n) is C/n for all n ≥ N; reason: this is how the proof (Appendix I.3, pp. 103–104) uses the tables; duplicate rows appear once
--   - reading: Assumption 3 and footnote 5's Assumption D.1 along the sequence → one constant c_m for all n; D.1 with fixed c1, c2 for all n; reason: the proof's constants do not vary with n
--   - reading: t̂_χ defined by P(‖B‖ > t̂_χ | D) = χ → the upper χ-quantile inf{t ≥ 0 : P(‖B‖ > t | D) ≤ χ} of the conditional law (multipliers h_ij i.i.d. N(0,1)); reason: an exact solution need not exist for a law with atoms; the quantile is the exact solution when one exists
--   - reading: ν_s(S_x) ≍ ω_x s^{-1/(ρx-1)}, ν_s(S_z) ≍ ω_z s^{-1/(ρz-1)} (Assumptions G.1–G.2, ρ ∈ [1,2]) → PolyDecay with the two constants of ≍ explicit and ρ ∈ (1,2]; reason: ρ = 1 makes the exponent undefined; the constants of ≍ are part of the decay's constants
--   - reading: the maintained conditions of Section 2.1 and the standing restriction µ ≤ λ ≤ 1 (p. 12) → hypothesis Standing M κx κz σ̄; 0 < µ_n ≤ λ_n < 1 follows from Assumption D.1 and λ_n = µ_n^ι, ι ≤ 1; reason: the paper imposes these throughout (pp. 5–6, 12)
--   - encoding: i.i.d. sample (Z_i, X_i, Y_i), i = 1..n → a sample D : Fin n → 𝒵 × 𝒳 × ℝ with the product law sampleLaw M n = P^{⊗n}; reason: standard encoding of an i.i.d. sample
--   - encoding: RKHSs H_x, H_z of kernels k_x, k_z with h(x) = ⟨h, k_x(x,·)⟩ → separable real Hilbert spaces H_x, H_z with measurable feature maps ψ, ϕ whose spans are dense; h(x) = ⟪h, ψ(x)⟫; reason: every RKHS is such a space with its canonical feature map, and only inner products of features enter the paper
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, Corollary 1, p. 16

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace UniformKIV

/-- **Corollary 1** (Uniform confidence sets) — corrected. Lob, Singh and Vijaykumar, *Uniform
inference for kernel instrumental variable regression*, arXiv:2511.21603v3, Corollary 1, p. 16
(PDF 16).

Under the assumptions of Theorem 1, the uniform confidence band in Algorithm 2 is `O(1/n)`-valid.

**Formalization Note.** The statement is asymptotic and is read as in its proof (Appendix I.3,
PDF 103–104). Regularization is a sequence `(λ_n, µ_n)` with `λ_n = µ_n^ι`, `ι ∈ (0,1]` (the regime
of Table 1, `λ ≥ µ`; `λ = µ` is `ι = 1`), and `0 < µ_n ≤ λ_n < 1` follows (Assumption D.1 gives `µ_n, λ_n ∈ (0,1)`, and
`µ_n ≤ µ_n^ι` for `ι ≤ 1`). Table 2's relations are polynomial
gaps (the proof uses `B/L = O(n^{-ε1})`, `Δ/L = O(n^{-ε2})`): `n ≪ f` is `n^{1+ε} ≤ K f` and `n ≫ g`
is `g ≤ K n^{1-ε}` for one `ε > 0`, `K > 0` and all `n ≥ 1`; rows `R^{(1)}_res`, `R^{(3)}_res`
duplicate `Q^{(1)}_res`, `Q^{(4)}_res` and appear once. Table 3's inequalities are hypotheses (the
duplicate rows once). Low effective dimension is `PolyDecay` for `S_x` and `S_z`; Assumption 3 holds
with one constant `c_m` along the sequence; footnote 5's Assumption D.1 holds with fixed `c1, c2`.
`O(1/n)` is `C/n` for a constant `C` (depending on the model and the sequences) and all `n ≥ N`.
Corrections (added hypotheses): the noise floor `E(ε²|Z) ≥ σ̲² > 0` a.s. of Proposition 2, on which
the proof's variance lower bound `L` rests, and Proposition 1's regularization condition
`µ_n^β r < λ_n^{1/2}` for all large `n` (Appendix I.2.1 calls it the maintained regularization
condition and asserts it follows from `β ≥ 1/2 ≥ ι/2`; since `λ_n → 0` under Table 2 it does hold
eventually unless `ι = 1`, `β = 1/2`, `r ≥ 1`, the one case it excludes). The band is `confBand`, `[ĥ(x) ± t̂_χ n^{-1/2} κx {1 + 1/log n}]`, and validity
is `P(h0(x) ∈ Ĉ_{1-χ}(x) for all x) ≥ 1 - χ - C/n`, with `h0(x) = ⟪h0, ψ(x)⟫`. -/
theorem corollary_1 {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar σlow : ℝ) (hM : Standing M κx κz σbar)
    (hNF : NoiseFloor M σlow)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (ρx ρz ωx ωz clx cux clz cuz : ℝ)
    (hGx : PolyDecay (Sx M) ρx ωx clx cux) (hGz : PolyDecay (Sz M) ρz ωz clz cuz)
    (ι : ℝ) (hι0 : 0 < ι) (hι1 : ι ≤ 1)
    (μ lam : ℕ → ℝ)
    (hregime : ∀ n, lam n = μ n ^ ι)
    (hA3 : ∃ cm : ℝ, ∀ n, StrongInstrument M (μ n) (lam n) cm ρx)
    (hD1 : ∃ c1 c2 : ℝ, ∀ n, AssumptionD1 α (μ n) (lam n) c1 c2)
    (hbias : ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → μ n ^ β * r < lam n ^ ((1 : ℝ) / 2))
    (hTable2 : ∃ ε > (0 : ℝ), ∃ K > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ (1 + ε) ≤ K * lam n ^ (-(ρx + 2 * α)) ∧
      μ n ^ (-1 : ℝ) * lam n ^ (-(3 * ρx - 3)) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-1 : ℝ) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 : ℝ) * lam n ^ (2 * α - 2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + 2 * ρz)) * lam n ^ (2 * α - 1 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(1 + ρz)) * lam n ^ (-3 / 2 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-3 : ℝ) * lam n ^ (-2 + ρx) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-(3 / 2 + ρz)) * lam n ^ (α - 1 + ρx / 2) ≤ K * (n : ℝ) ^ (1 - ε) ∧
      μ n ^ (-4 / 3 - 2 / 3 * ρz) * lam n ^ (-4 / 3 + ρx / 3) ≤ K * (n : ℝ) ^ (1 - ε))
    (hTable3 : 2 * ρx < 3 + 2 * α - 1 / ι ∧ ρx + 2 * α > 1 / ι ∧
      ι * (4 * α + 2 * ρx - 2) > 4 ∧ ι * (4 * α + 2 * ρx - 1) > 1 + 2 * ρz ∧
      ι * (4 * α + 3 * ρx - 3) > 2 * (1 + ρz) ∧ ι * (2 * α + 2 * ρx - 2) > 3 ∧
      ι * (6 * α + 3 * ρx - 2) > 3 + 2 * ρz ∧ ι * (6 * α + 4 * ρx - 4) > 2 * ρz + 4)
    (χ : ℝ) (hχ0 : 0 < χ) (hχ1 : χ < 1) :
    ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, N ≤ n →
      1 - χ - C / n ≤ (sampleLaw M n {D | ∀ x : 𝒳,
        ⟪M.h0, M.ψ x⟫_ℝ ∈ confBand M n D (μ n) (lam n) χ κx x}).toReal := by sorry

end UniformKIV
