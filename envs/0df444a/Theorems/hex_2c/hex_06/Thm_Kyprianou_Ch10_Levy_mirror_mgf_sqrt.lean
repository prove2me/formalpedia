-- Prove2me | Theorems.hex_2c.hex_06.Thm_Kyprianou_Ch10_Levy_mirror_mgf_sqrt
-- name    : Kyprianou.Ch10.Levy.mirror_mgf_sqrt
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T05:14:34.657733+00:00
-- url     : https://prove2.me/theorems/2c060144-f27a-5120-a046-b16a4d3aca53
-- title:
--   Exponential moments of the mirrored marginal via the spectrally negative mgf theorem, corrected Gaussian variance
-- statement:
--   Let $T$ be a branching mechanism parameter set and let $\nu$ be the embedded jump measure on $\mathbb{R}$ obtained by pushing $T.jumps$ forward along the inclusion $\mathbb{R}_{\ge 0} \hookrightarrow \mathbb{R}$, assumed to be a L\u00e9vy measure, with mirror $\nu^{-} = \nu \circ (x \mapsto -x)^{-1}$ also a L\u00e9vy measure, and with $\nu$ supported on $[0, \infty)$ (so $\nu((-\infty, 0)) = 0$). Let $X$ be a process on a probability space whose marginals have the L\u00e9vy--Khintchine characteristic function $\mathbb{E}[e^{i\xi X_t}] = \exp(t \cdot \psi_{(\mathrm{drift}, \sigma^2, \nu)}(\xi))$, where $\sigma^2 = T.\mathrm{gaussianVariance}$ is the corrected Gaussian variance (the identity supplied by the corrected L\u00e9vy--It\u00f4 decomposition with $\sigma = \sqrt{T.\mathrm{gaussianVariance}}$, B1$'$). Then for every $t \ge 0$ and $\theta \ge 0$, the mirrored marginal $-X_t$ has finite exponential moment $\mathbb{E}[e^{\theta(-X_t)}] < \infty$ and $\mathbb{E}[e^{\theta(-X_t)}] = \exp(t \cdot \mathrm{tripletLaplace}(\mathrm{drift}, \sigma, \nu^{-}, \theta))$, where $\sigma^2$ is the Gaussian variance. The proof applies the spectrally negative mgf theorem `positiveMGFOfSpectrallyNegativeTripletLawV1` to the mirrored law $\mu_t^{-}$ with the mirrored triple $(-\mathrm{drift}, \sigma^2, \nu^{-})$; its spectral-negativity hypothesis $\nu^{-}([0, \infty)) = 0$ follows because negation sends $[0, \infty)$ to $(-\infty, 0]$, which is the union of the null sets $(-\infty, 0)$ and $\{0\}$. This is the F2$'$ step of the Laplace identification in the L\u00e9vy--Khintchine existence theorem for spectrally positive L\u00e9vy processes in Kyprianou Chapter 10; it replaces the published `mirror_mgf` (a5461fdf), whose `hChar` triple carried $T.\mathrm{gaussianVariance}^2$ and was therefore internally inconsistent (it pinned the process to variance $v^2 t$ while claiming the mgf with variance $v t$).\n\n**Formalization Note** The mirrored law is `P.map (fun \omega => -(X t \omega))`; the characteristic-function identity for it is `mirror_charFun_sqrt` (F1$'$, 2b965349); $\psi$ is `Kyprianou.Ch01.levyTripleExponent`; the Laplace exponent is `Kyprianou.Ch08.tripletLaplace`.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 5 scope (SCOPE.md Block F, F2), Levy-Khintchine existence; corrected triple from B1-prime (corrected_apply_sqrt) and F1-prime (mirror_charFun_sqrt).

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Levy.mirror_mgf_sqrt
    (T : Kyprianou.Ch10.Mechanism.Parameters)
    (hν : ProbabilityTheory.IsLevyMeasure (T.jumps.map ((↑) : ℝ≥0 → ℝ)))
    (hνm : ProbabilityTheory.IsLevyMeasure
      ((T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg))
    (hνIio : (T.jumps.map ((↑) : ℝ≥0 → ℝ)) (Set.Iio 0) = 0)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ)
    (hX : ∀ t, AEMeasurable (X t) P)
    (hChar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (X t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          Kyprianou.Ch01.levyTripleExponent
            ⟨T.drift, T.gaussianVariance, T.jumps.map ((↑) : ℝ≥0 → ℝ), hν⟩ ξ))
    (σ : ℝ) (hσ : σ ^ 2 = (T.gaussianVariance : ℝ))
    (t : ℝ≥0) (θ : ℝ) (hθ : 0 ≤ θ) :
    Integrable (fun x : ℝ => Real.exp (θ * x))
        (P.map (fun ω => -(X t ω))) ∧
    (∫ x : ℝ, Real.exp (θ * x) ∂(P.map (fun ω => -(X t ω)))) =
      Real.exp ((t : ℝ) *
        Kyprianou.Ch08.tripletLaplace T.drift σ
          ((T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg) θ) := by
  sorry
