-- Prove2me | Theorems.hex_21.hex_03.Thm_Auto_derivativeEstimateForG
-- name    : Auto.derivativeEstimateForG
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:52:00.156154+00:00
-- url     : https://prove2.me/theorems/2103c212-11bf-40f6-9ee4-63f089338097
-- title:
--   Auto: derivative Estimate For G
-- statement:
--   **Lemma.**
--
--   Let $N\in \mathbb{N}$, $\nu\in [-1,0)$ and let $H(x)=(1-x)^{\nu}-1$ for $x\in [0,1)$. Then for $x\in
--   [0,e^{-3\pi/16}]$, we have
--
--   $$
--   |H^{(N)}(x)| \leq C_{\text{L:derivative-estimate-for-G},N},
--   $$
--
--   where $C_{\text{L:derivative-estimate-for-G},N}= N! \left(1 - e^{-3\pi/16}\right)^{-(N+1)}$.
--
--   See also `Auto.derivativeEstimateForG`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11322-L11379
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11322-L11379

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

theorem Auto.derivativeEstimateForG (N : ℕ) {nu x : ℝ}
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (hx : x ∈ Set.Icc (0 : ℝ) (Real.exp (-3 * Real.pi / 16))) :
    |iteratedDeriv N (fun y : ℝ => (1 - y) ^ nu - 1) x| ≤
      C_derivativeEstimateForG N := by sorry
