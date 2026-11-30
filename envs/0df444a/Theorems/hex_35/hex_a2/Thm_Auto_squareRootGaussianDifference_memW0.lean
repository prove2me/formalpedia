-- Prove2me | Theorems.hex_35.hex_a2.Thm_Auto_squareRootGaussianDifference_memW0
-- name    : Auto.squareRootGaussianDifference_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:18:20.907126+00:00
-- url     : https://prove2.me/theorems/35a26fea-47c1-580c-9ace-14cec607a06b
-- title:
--   Auto: square Root Gaussian Difference mem W0
-- statement:
--   **Proposition.**
--
--   For every $a\in\mathrm{A}$ and $j\in\mathbb{Z}$
--   we have that $s(a,j)$ is a well-defined function in $W_0(\mathbb{R})$. Consequently, if $\gamma \in
--     \Gamma$ and $i\in [k)$, $j\in \mathbb{Z}$, then $(s_{\gamma})_{i,j}$ is a well-defined function in
--     $W_0(\mathbb{R})$.
--
--   See also `Auto.sMultiplier_memW0`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L195-L204
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L195-L204

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.squareRootGaussianDifference_memW0 {a : ℤ → ℝ}
    (ha : SpacedSequence a) (j : ℤ) :
    MemW0 (squareRootGaussianDifference a ha j) := by sorry
