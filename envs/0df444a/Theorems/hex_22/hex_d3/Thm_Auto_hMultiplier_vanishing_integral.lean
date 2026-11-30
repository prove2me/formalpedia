-- Prove2me | Theorems.hex_22.hex_d3.Thm_Auto_hMultiplier_vanishing_integral
-- name    : Auto.hMultiplier_vanishing_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:53:05.277664+00:00
-- url     : https://prove2.me/theorems/22d35dee-561f-5e51-ad2b-afe87cb99e40
-- title:
--   Auto: h Multiplier vanishing integral
-- statement:
--   **Proposition (H vanishing integral).**
--
--   For $\gamma=(k,u,a)\in \Gamma$, $i\in [k)$, $j\in \mathbb{Z}$, and $z\in \mathbb{R}$,
--
--   $$
--      \int_{\mathbb{R}} (H_{\gamma})_{i,j}(z+p,p)\,dp=0.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1765-L1819
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1765-L1819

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

theorem Auto.hMultiplier_vanishing_integral {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) (z : ℝ) :
    (∫ p : ℝ, hMultiplier γ i j (z + p, p)) = 0 := by sorry
