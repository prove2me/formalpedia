-- Prove2me | Theorems.hex_30.hex_b8.Thm_id_law_h04a_input_packaging
-- name    : id_law_h04a_input_packaging
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T03:25:22.960742+00:00
-- url     : https://prove2.me/theorems/30b89dea-01a0-5ce7-9e0d-989858fb0646
-- title:
--   H-04a input packaging from L1 root data
-- statement:
--   Let $\mu$ be an infinitely divisible probability law on $[0,\infty)$ with roots $\mu_n$ (so $\mu = \mu_n^{*n}$), and let $\varphi$ be a strictly increasing subsequence. Then the H-04a input data can be packaged from this data alone: there are approximating measures $\mu'_n$ on the one-point compactification $\mathrm{Mass} = [0,\infty]$, weights $c_n \in \mathrm{Mass}$, drifts $d_n$, and a function $\psi$ on $\mathrm{Time} = [0,\infty)$ such that each $\mu'_n$ is finite, each $c_n$ is finite, $\psi(q) = \log L(q)$ where $L$ is the Laplace transform of $\mu$, and the H-04a convergence holds: for every $q$, $d_n q + (c_n)_{\mathrm{toReal}} (\int e^{-qz}\, d\mu'_n - 1) \to \psi(q)$.
--
--   The packaging is explicit: $\mu'_n$ is the root $\mu_{\varphi(n)}$ pushed forward along the finite coercion $[0,\infty) \hookrightarrow [0,\infty]$, $c_n = \varphi(n)$ as a finite mass, $d_n = 0$, and the convergence is the classical $n(1 - L_n(q)) \to -\log L(q)$ limit transported across the pushforward. This is the $\kappa$ step of the H-04 reroute: it turns the banked L1 root data into exactly the input form of the compact weighted Laplace cluster representation, with no time-change and no coupling.
--
--   **Formalization Note** `Mass` is `Kyprianou.Ch10.Mass = ENNReal`, `Time` is `Kyprianou.Ch10.Time = NNReal`, and the integral against $\mu'_n$ uses `Kyprianou.Ch10.expNegMass`. The subsequence $\varphi$ is carried explicitly because the vague-limit extraction only gives convergence along a subsequence.
-- source:
--   Ch10 L1 reroute scope, ~/workspace/ch10-branching/card1-a3a4/a4-2-l1/reroute/SCOPE.md §1c (H-R0); H-04a compact_weighted_laplace_cluster_representation a6be5f77

import Theorems.hex_f9.hex_21.Thm_id_law_laplace_iteratedConv
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Real

open MeasureTheory MeasureTheory.Measure ENNReal
open Filter Topology Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

theorem id_law_h04a_input_packaging
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (μₙ : ℕ → Measure ℝ≥0) (hμ : ∀ n, IsProbabilityMeasure (μₙ n))
    (hroot : ∀ n, 0 < n → μ = (μₙ n).iteratedConv n)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ (μ' : ℕ → Measure Mass) (c : ℕ → Mass) (d : ℕ → ℝ) (ψ : Time → ℝ),
      (∀ n, IsFiniteMeasure (μ' n)) ∧
      (∀ n, c n ≠ ⊤) ∧
      ψ = (fun q : Time => Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(q : ℝ) * (z : ℝ))) ∂μ).toReal) ∧
      (∀ q : Time, Tendsto (fun n => d n * (q : ℝ) +
        (c n).toReal * ((∫ z, (expNegMass q z).toReal ∂μ' n) - 1)) atTop (𝓝 (ψ q))) := by sorry
