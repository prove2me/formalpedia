-- Prove2me | Theorems.hex_1c.hex_b0.Thm_Auto_sumLMultiplierConvergenceL1
-- name    : Auto.sumLMultiplierConvergenceL1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:55:06.631803+00:00
-- url     : https://prove2.me/theorems/1cb0ce9f-a015-57e5-996d-a7ba589a2444
-- title:
--   Auto: sum LMultiplier Convergence L1
-- statement:
--   **Proposition (Properties of L multipliers).**
--
--   Let $\gamma=(k,u,a)\in \Gamma$ and $\iota \in\mathcal{I}_{\gamma}$. Then
--    $L_{\gamma,\iota}$ is a well-defined element of $\mathcal{X}_k$. In addition, if $i
--   \in [k)$ and $j\in \mathbb{Z}$ then
--
--   $$
--   (H_{\gamma})_{i,j} = \sum_{\iota \in\mathcal{I}_{\gamma}} (L_{\gamma,\iota})_{i,j},
--   $$
--
--   where the sum on the right converges in $L^1$.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2842-L2854
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2842-L2854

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

theorem Auto.sumLMultiplierConvergenceL1 {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) :
    MemDoubleSequence γ.k (lMultiplier γ ι) ∧
      ∀ i : Fin γ.k, ∀ j : ℤ,
        Tendsto (fun N : ℕ =>
          eLpNorm (lMultiplierPartialSum γ i j N - hMultiplier γ i j) 1 volume)
          atTop (nhds 0) := by sorry
