-- Prove2me | Theorems.hex_0c.hex_1a.Thm_Auto_lMultiplierAtScale_tendsto_zero
-- name    : Auto.lMultiplierAtScale_tendsto_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:47:50.882125+00:00
-- url     : https://prove2.me/theorems/0c1ad47b-74a9-5469-8e2e-4af95720c218
-- title:
--   Auto: l Multiplier At Scale tendsto zero
-- statement:
--   **Lemma.**
--
--   Let $\gamma=(k,u,a)\in \Gamma$, $i\in [k)$, $j\in \mathbb{Z}$, $t>0$. Then
--
--   $$
--   \lim_{t\to \infty} (L_{\gamma,t})_{i,j} = 0 \quad\text{in}\;L^1.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2367-L2384
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2367-L2384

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

theorem Auto.lMultiplierAtScale_tendsto_zero
    {n : ℕ} (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) :
    Tendsto (fun t : ℝ => eLpNorm (lMultiplierAtScale γ t i j) 1 volume)
      atTop (nhds 0) := by sorry
