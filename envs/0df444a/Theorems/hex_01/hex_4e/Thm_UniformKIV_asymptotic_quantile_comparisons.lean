-- Prove2me | Theorems.hex_01.hex_4e.Thm_UniformKIV_asymptotic_quantile_comparisons
-- name    : UniformKIV.asymptotic_quantile_comparisons
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:36:07.655715+00:00
-- url     : https://prove2.me/theorems/014ef9ac-416a-575b-9aaf-20991a269b73
-- title:
--   Quantile comparisons at polynomial relative accuracy for KIV
-- statement:
--   Under the hypotheses of Theorem 1, write $e_n=\sqrt n\|\hat h-h_0\|$ and $t_n=\hat t_\chi$. There exist deterministic lower and upper comparison quantiles $q_{-,n},q_{+,n}$ and a common error bound $d_n$ such that eventually $q_{-,n}>0$ and $d_n/q_{-,n}\le K n^{-a}$ for fixed positive $K,a$. Outside an event of probability at most $1/n$,
--   $$q_{-,n}-d_n\le t_n\le q_{+,n}+d_n.$$
--   The estimator satisfies
--   $$P(e_n\le q_{-,n}+d_n)\ge1-\chi-2/n,\qquad P(e_n\le q_{+,n}-d_n)\le1-\chi+2/n.$$
--
--   These are the two deterministic quantile comparisons used in the incremental-factor proof, with a common upper bound for the bootstrap error and the sum of the estimator coupling error and bias.
-- source:
--   Lob, Singh and Vijaykumar, https://arxiv.org/pdf/2511.21603v3, Appendix I.3, pp. 103–104; Singh and Vijaykumar, https://arxiv.org/pdf/2302.06578, proof of Proposition 1(a), pp. 65–66, steps 1–2 for each comparison.

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory
open Filter UniformKIV

theorem UniformKIV.asymptotic_quantile_comparisons {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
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
