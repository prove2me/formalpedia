-- Prove2me | Theorems.hex_11.hex_b8.Thm_id_law_drift_extraction
-- name    : id_law_drift_extraction
-- status  : Open
-- author  : @pageman
-- created : 2026-12-07T14:35:56.119026+00:00
-- url     : https://prove2.me/theorems/11b8828c-37aa-5ace-9043-2466025c9659
-- title:
--   Drift extraction for rescaled convolution roots, along the vague-limit subsequence (twin's nu)
-- statement:
--   DRIFT EXTRACTION (L1-6) for the Levy-Khintchine representation of an infinitely divisible law on $\mathbb{R}_{\ge 0}$ (Sato, Levy Processes and Infinitely Divisible Distributions, Theorem 21.5). Let $\mu$ be an infinitely divisible probability measure on $\mathbb{R}_{\ge 0}$ with a root sequence $(\mu_n)$ of probability measures satisfying $\mu = \mu_n^{*n}$ for every $n \ge 1$, and let $\nu$ be the vague limit of the rescaled roots $n \cdot \mu_n$ along a strictly monotone subsequence $\varphi$ (the measure from the proved twin $id_law_vague_limit_away0$, theorem 86ce12cc-1e3d-5c89-9bdd-3057f835af19, with $\nu(\{0\}) = 0$ and vague convergence on continuous compactly supported test functions vanishing on some $[0,a)$, $a>0$). Then there is a drift $d \ge 0$, INDEPENDENT of $\delta$ and of $\theta$, such that for every $\delta > 0$ and every $\theta \ge 0$, $$\varphi(n) \int_{(0,\delta)} (1 - e^{-\theta z})\,d\mu_{\varphi(n)} \longrightarrow d\theta + \int_{(0,\delta)} (1 - e^{-\theta z})\,d\nu.$$ The affine-in-$\theta$ form of the limit is the content: the small-jump part of the Laplace exponent is linear in $\theta$ up to the $\nu$-integral. **Formalization Note** The convolution power is the StochLean recursion Measure.iteratedConv; $n \cdot \mu_n$ is the natural-number scalar multiple of the measure. The $\nu$ in this statement is the TWIN's $\nu$ (from 86ce12cc); the published L1-4's $\nu$ is identified with it later via L1-5's Laplace identification (both are vague limits of the same array on $C_c((0,\infty))$, pinned by the subsequence-independent exponent $v$). **Deviation from SCOPE section (d) recorded explicitly** SCOPE states the limit for the FULL sequence $n \to \infty$. This node states it ALONG the twin's subsequence $\varphi$: the full-sequence form needs subsequence-independence of the vague limit, which is exactly L1-5's Laplace-identification content and so is circular at this stage (L1-5 needs the drift $d$ from this node). The $\varphi$-form is what is provable from the twin, and it suffices downstream: L1-5 and the L1-8 assembly need only $(d, \nu)$ and the identity $v(\theta) = d\theta + \int (1-e^{-\theta z})\,d\nu$, all subsequence-free. **Method (limsup/liminf sandwich)** Write the small part as $\theta \cdot n\int_{(0,\delta)} z\,d\mu_n + O(\theta^2 \cdot n\int_{(0,\delta)} z^2\,d\mu_n)$ (Taylor with remainder $0 \le \theta z - (1-e^{-\theta z}) \le \theta^2 z^2/2$). The error is controlled WITHOUT any $\nu$-integrability: on $(0,\delta)$ with $\delta \le 1$, $1-e^{-z} \ge z/2$, so $n\int_{(0,\delta)} z\,d\mu_n \le 2n(1-L_n(1)) \to 2v(1) < \infty$ by the proved $id_law_laplace_iteratedConv$ (L1-1), and then $n\int_{(0,\delta)} z^2\,d\mu_n \le \delta \cdot n\int_{(0,δ)} z\,d\mu_n \to 0$ as $\delta \to 0$; $d$ is the common limit via a diagonal $\delta \to 0$ argument, and $\theta$-affinity falls out of the same estimate. Falsify-first: block-d/falsify_l16.py verifies the limit $A_n(\theta,\delta) \to d\theta + \int_{(0,\delta)}(1-e^{-\theta z})\,d\nu$ numerically on all five models (pure drift, Gamma(2), compound Poisson + drift, stable-1/2, heavy tail $z^{-2}dz$ on $[1,\infty)$ with $\psi'(0+) = -\infty$), worst error $6.97\times 10^{-3}$ at $n=500$, and verifies both error-control inequalities. The proof must never read drift as $-\psi'(0+)$, never assume $\int_{z\ge 1} z\,\nu < \infty$ or $\psi''(0) < \infty$, never need $\psi''$ pointwise at 0, and never use an uncompensated $\int(e^{-\theta z}-1)\,\nu$.
-- source:
--   Ch10 heaviest-first step 1, L1 scope SCOPE.md sections (d)/(e.1)/(g); Sato, Levy Processes and Infinitely Divisible Distributions, Theorem 21.5. L1-6 drift extraction; nu is the twin's nu from id_law_vague_limit_away0 (86ce12cc-1e3d-5c89-9bdd-3057f835af19).

import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory MeasureTheory.Measure ENNReal
open Filter Topology
open scoped NNReal ENNReal

theorem id_law_drift_extraction
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (μₙ : ℕ → Measure ℝ≥0) (hμ : ∀ n, IsProbabilityMeasure (μₙ n))
    (hroot : ∀ n, 0 < n → μ = (μₙ n).iteratedConv n)
    (ν : Measure ℝ≥0) (φ : ℕ → ℕ) (hφ : StrictMono φ) (hν0 : ν {0} = 0)
    (hvague : ∀ f : ℝ≥0 → ℝ, Continuous f → HasCompactSupport f →
      (∃ a : ℝ≥0, 0 < a ∧ ∀ z, z < a → f z = 0) →
      Tendsto (fun n => ∫ z, f z ∂((φ n) • μₙ (φ n))) atTop (𝓝 (∫ z, f z ∂ν))) :
    ∃ d : ℝ≥0, ∀ δ : ℝ≥0, 0 < δ → ∀ θ : ℝ≥0,
      Tendsto (fun n => (φ n : ℝ) * ∫ z in Set.Ioo (0 : ℝ≥0) δ,
          (1 - Real.exp (-(θ : ℝ) * (z : ℝ))) ∂(μₙ (φ n))) atTop
        (𝓝 ((d : ℝ) * (θ : ℝ) +
          ∫ z in Set.Ioo (0 : ℝ≥0) δ,
            (1 - Real.exp (-(θ : ℝ) * (z : ℝ))) ∂ν)) := by sorry
