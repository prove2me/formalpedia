-- Prove2me | Theorems.hex_00.hex_1c.Thm_UniformKIV_asymptotic_quantile_comparisons_v2
-- name    : UniformKIV.asymptotic_quantile_comparisons_v2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:23:00.892914+00:00
-- url     : https://prove2.me/theorems/001cd488-72e2-55a1-85f0-9bce6441320c
-- title:
--   Quantile comparisons at polynomial relative accuracy for KIV (well-specified first stage)
-- statement:
--   Assume the hypotheses of Theorem 1 as corrected in this mission, including the well-specified first stage: for every $f\in H_x$ there is $u\in H_z$ with $E\{f(X)\mid Z\}=u(Z)$ almost surely. Fix $\chi\in(0,1)$. Write
--
--   $$e_n=\sqrt n\,\|h_0-\hat h\|_{H_x},\qquad t_n=\hat t_\chi ,$$
--
--   where $\hat h$ is the KIV estimator and $\hat t_\chi$ the upper $\chi$-quantile of the bootstrap norm $\|B\|$ given the data, both computed with the regularization $(\mu_n,\lambda_n)$.
--
--   Then there are constants $a,K>0$ and deterministic sequences $q_{-,n}$, $q_{+,n}$ (comparison quantiles) and $d_n$ (a common error bound) such that for all sufficiently large $n$:
--
--   1. $q_{-,n}>0$ and $d_n/q_{-,n}\le K n^{-a}$;
--   2. outside an event of probability at most $1/n$,
--   $$q_{-,n}-d_n\le t_n\le q_{+,n}+d_n ;$$
--   3. the estimator error satisfies
--   $$P(e_n\le q_{-,n}+d_n)\ge 1-\chi-\tfrac2n,\qquad P(e_n\le q_{+,n}-d_n)\le 1-\chi+\tfrac2n .$$
--
--   In the paper, $q_{\mp,n}$ are quantiles of the norm of the Gaussian element with covariance $\Sigma$, $d_n$ collects the bias $B$ (Proposition 1) and the coupling errors $\Delta=Q+R$ (Theorems 2 and 3), and the ratio $d_n/q_{-,n}$ is controlled by the variance lower bound $L$ (Proposition 2). These are the two quantile comparisons that the incremental-factor argument (Singh and Vijaykumar, Proposition 1(a)) turns into validity and sharpness with $\eta=1/n$ and $\delta=1/\log n$.
--
--   **Formalization Note.** This supersedes `UniformKIV.asymptotic_quantile_comparisons`, which was disproved by a model with a misspecified first stage; the only change is the added hypothesis `hWS`.
-- source:
--   Lob, Singh and Vijaykumar, Uniform inference for kernel instrumental variable regression, arXiv:2511.21603v3, https://arxiv.org/abs/2511.21603, Appendix I.3 (proof of Theorem 1), pp. 103-104; Singh and Vijaykumar, Kernel ridge regression inference, arXiv:2302.06578, https://arxiv.org/abs/2302.06578, proof of Proposition 1(a), pp. 64-66 (steps 1-2 for each comparison).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory
open Filter UniformKIV

theorem UniformKIV.asymptotic_quantile_comparisons_v2 {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar σlow : ℝ) (hM : Standing M κx κz σbar)
    (hNF : NoiseFloor M σlow)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (hWS : ∀ f : Hx, ∃ u : Hz, condExp zSigma M.P (fun o => ⟪f, M.ψ o.2.1⟫_ℝ) =ᵐ[M.P]
      fun o => ⟪u, M.ϕ o.1⟫_ℝ)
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
    ∃ (a K : ℝ) (d qlo qhi : ℕ → ℝ), 0 < a ∧ 0 < K ∧
      ∀ᶠ n : ℕ in atTop,
        let P := sampleLaw M n
        let t := fun D => tHat M n D (μ n) (lam n) χ
        let e := fun D => Real.sqrt n * ‖M.h0 - hHat M n D (μ n) (lam n)‖
        0 < qlo n ∧ d n / qlo n ≤ K * (n : ℝ) ^ (-a) ∧
        (∃ E : Set (Fin n → 𝒵 × 𝒳 × ℝ), P.real Eᶜ ≤ 1/(n:ℝ) ∧
          ∀ x ∈ E, qlo n - d n ≤ t x ∧ t x ≤ qhi n + d n) ∧
        1 - χ - 2*(1/(n:ℝ)) ≤ P.real {x | e x ≤ qlo n + d n} ∧
        P.real {x | e x ≤ qhi n - d n} ≤ 1 - χ + 2*(1/(n:ℝ)) := by sorry
