-- Prove2me | Theorems.hex_17.hex_4a.Thm_Auto_standardBumpProperties_fourierShape
-- name    : Auto.standardBumpProperties_fourierShape
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:43:56.654679+00:00
-- url     : https://prove2.me/theorems/174ab146-bc8a-5281-b0c6-2715474acfad
-- title:
--   Auto: standard Bump Properties fourier Shape
-- statement:
--   **Proposition (standard bump).**
--
--   The limit $\lim_{l\to \infty} \Phi_l$ exists in $L^\infty$  and $L^1$ sense and is a Schwartz
--   function $\Phi$
--   whose Fourier transform takes values in $[0,1]$, is supported in $[-1,1]$, and constant $1$
--   on $[-1/2,1/2]$.
--
--   It satisfies for every $m,N\in\mathbb{N}$ and every $x\in\mathbb{R}$,
--
--   $$
--       \|  (\widehat{\Phi^{(m)}})^{(N)}  \|_\infty \le \tilde{C}_{\text{standard bump},m,N}
--   $$
--
--   and
--
--   $$
--   |\Phi^{(m)}(x)| \le C_{\text{standard bump},m,N} \langle x\rangle^N,
--   $$
--
--   where $\tilde{C}_{\text{standard bump},m,N}=2^{4m + 2N^2 + 5N}$ and $C_{\text{standard
--   bump},m,N}=2^{4m+2N^2+6N+2}.$
--
--   See also `Auto.standardBumpProperties`,
--   `Auto.standardBumpProperties_l1Convergence`,
--   `Auto.standardBumpProperties_linfConvergence`,
--   `Auto.standardBumpProperties_schwartz`,
--   `Auto.standardBumpProperties_fourierDerivativeEstimate`,
--   `Auto.standardBumpProperties_derivativeDecay`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3057-L3065
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L3057-L3065

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.standardBumpProperties_fourierShape :
    (∀ xi : ℝ, ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧
      𝓕 (fun x : ℝ => (standardBump x : ℂ)) xi = r) ∧
    Function.support (𝓕 (fun x : ℝ => (standardBump x : ℂ))) ⊆ Set.Icc (-1 : ℝ) 1 ∧
    ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      𝓕 (fun x : ℝ => (standardBump x : ℂ)) xi = 1 := by sorry
