-- Prove2me | Theorems.hex_05.hex_07.Thm_Auto_sandwichSumsL1
-- name    : Auto.sandwichSumsL1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:57:54.276911+00:00
-- url     : https://prove2.me/theorems/05070100-6aa5-538f-a9cc-e68da015ccae
-- title:
--   Auto: sandwich Sums L1
-- statement:
--   **Lemma.**
--
--   Let $\gamma=(k,u,a)\in \Gamma$.
--   Assume $X, X_\iota\in \mathcal{X}_k$ for $\iota\in \mathcal{I}_{\gamma}$ are such that for every
--   $i\in [k)$, $j\in\mathbb{Z}$, $X_{i,j}=\sum_{\iota\in \mathcal{I}_{\gamma}} (X_\iota)_{i,j}$ holds
--   in $L^1$.
--   Then for every $i\in [k), j\in\mathbb{Z}$,
--
--   $$
--   \mathbf{M}(\gamma,X,i)_j = \sum_{\iota\in \mathcal{I}_{\gamma}}
--   \mathbf{M}(\gamma,X_\iota,i)_j\quad\text{in}\;L^1.
--   $$
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2960-L2979
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2960-L2979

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

theorem Auto.sandwichSumsL1 {n : ℕ} (γ : GeometricParameters n) (X : DoubleSequence γ.k)
    (Xι : MultiplierIndex γ → DoubleSequence γ.k)
    (hX : MemDoubleSequence γ.k X)
    (hXι : ∀ ι, MemDoubleSequence γ.k (Xι ι))
    (hconverges : ∀ i : Fin γ.k, ∀ j : ℤ,
      Tendsto (fun N : ℕ => eLpNorm (multiplierIndexPartialSum γ Xι i j N - X i j) 1 volume)
        atTop (nhds 0)) :
    ∀ i : Fin γ.k, ∀ j : ℤ,
      Tendsto (fun N : ℕ =>
        eLpNorm (sandwichMultiplierIndexPartialSum γ Xι i j N - sandwichKernel γ X i j) 1 volume)
          atTop (nhds 0) := by sorry
