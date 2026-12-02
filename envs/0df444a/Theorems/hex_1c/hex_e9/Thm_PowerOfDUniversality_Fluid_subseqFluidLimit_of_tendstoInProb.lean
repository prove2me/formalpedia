-- Prove2me | Theorems.hex_1c.hex_e9.Thm_PowerOfDUniversality_Fluid_subseqFluidLimit_of_tendstoInProb
-- name    : PowerOfDUniversality.Fluid.subseqFluidLimit_of_tendstoInProb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:15:13.156151+00:00
-- url     : https://prove2.me/theorems/1ce98775-f90c-5347-be28-4691ac3f0eb9
-- title:
--   Deterministic fluid limit in probability $\Rightarrow$ subsequential weak $J_1$ limit
-- statement:
--   **Convergence in probability to a deterministic solution implies the subsequential fluid limit.**
--
--   Let $(Z_n)_{n\ge0}$ be processes on a probability space $(\Omega,\mathbb P)$ with values in $\mathbb R^{\mathbb N}$, indexed by $t\ge0$. Assume that
--
--   1. each path map $\omega\mapsto (Z_n(\omega,t))_{t\ge0}$ is (almost everywhere) measurable for the product σ-algebra,
--   2. almost every path of each $Z_n$ is càdlàg in $\ell^1$,
--   3. $q:[0,\infty)\to\mathbb R^{\mathbb N}$ is a deterministic solution of the integral equations (2.1) with initial value $q^\infty$,
--   4. $Z_n\to q$ locally uniformly in $\ell^1$ in probability: for every $T\ge0$ and $\varepsilon>0$,
--   $$\mathbb P\Big(\sup_{0\le s\le T}\|Z_n(s)-q(s)\|_1\ge\varepsilon\Big)\longrightarrow0 .$$
--
--   Then every subsequence of $(Z_n)$ has a further subsequence that converges weakly (Skorohod $J_1$, $\ell^1$ topology) to a limit satisfying (2.1), in the coupling form used in Theorems 2.1 and 4.1.
--
--   This is the standard passage from a deterministic fluid limit in probability to the weak-convergence formulation of Theorem 2.1: a fast subsequence converges almost surely by the Borel–Cantelli lemma, and the processes are modified on a null set to make every path càdlàg.
--
--   **Formalization Note.** The probability space is required to lie in `Type` (universe 0), as the coupling space of `SubseqFluidLimit` does; the probabilities of the (possibly non-measurable) events are outer measures.
-- source:
--   Mukherjee, Borst, van Leeuwaarden, Whiting, arXiv:1612.00723v2, Theorem 2.1 (p. 5) conclusion; Theorem 4.1 (p. 17). Standard: Billingsley, Convergence of Probability Measures, Thm 3.1/Borel–Cantelli.

import Mathlib
import Definitions.hex_93.hex_bb.Def_PowerOfDUniversality_Fluid_FluidSpace

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Fluid

theorem subseqFluidLimit_of_tendstoInProb {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (b : ℕ∞) (lam : ℝ) (qinf : ℕ → ℝ) (Z : ℕ → Ω → ℝ → ℕ → ℝ)
    (q : ℝ → ℕ → ℝ) (hq : IsFluidSolution b lam qinf q)
    (hmeas : ∀ n, AEMeasurable (fun ω (t : ℝ≥0) => Z n ω t) P)
    (hcad : ∀ n, ∀ᵐ ω ∂P, IsCadlagL1 (Z n ω))
    (hconv : ∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ENNReal.ofReal ε ≤ supDistL1 (Z n ω) q T}) atTop (𝓝 0)) :
    SubseqFluidLimit P b lam qinf Z := by sorry

end PowerOfDUniversality.Fluid
