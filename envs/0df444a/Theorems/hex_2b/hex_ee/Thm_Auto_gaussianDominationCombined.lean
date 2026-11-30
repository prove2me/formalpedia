-- Prove2me | Theorems.hex_2b.hex_ee.Thm_Auto_gaussianDominationCombined
-- name    : Auto.gaussianDominationCombined
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:26:51.094323+00:00
-- url     : https://prove2.me/theorems/2bee39bb-fb2f-5b9f-9a03-3dcf5d51afe2
-- title:
--   Auto: gaussian Domination Combined
-- statement:
--   **Proposition (Gaussian domination, combined).**
--
--   Set
--
--   $$
--   C_{\text{Gaussian domination, combined},0}=36,\qquad
--   C_{\text{Gaussian domination, combined},1}=2,\qquad
--   C_{\text{Gaussian domination, combined},2}=2^{153}.
--   $$
--
--   Let $\gamma=(k,u,a)\in\Gamma$ and assume $k\le n-1$. Let $i\in[k)$. For every $\iota\in\mathcal
--   I_\gamma$ there exists a finite set $\mathcal B=\mathcal B_{\gamma,i,\iota}$ with
--
--   $$
--   \#\mathcal B\le C_{\text{Gaussian domination, combined},0},
--   $$
--
--   and, for every $b\in\mathcal B$, an element $u_b\in[2)$, and, for every $(b,m)\in\mathcal
--   B\times\mathbb{N}^2$, a sequence pair $p_{b,m}\in{\rm A}^2$, such that
--
--   $$
--   \Delta(p_{b,m})\le C_{\text{Gaussian domination, combined},1}(\Delta_\gamma+|\iota_0|+|m|)
--   $$
--
--   and, for every $j\in\mathbb{Z}$ and $v\in\mathbb{R}^2$,
--
--   $$
--   |(N_{\gamma,\iota})_{i,j}(v)|
--   \le C 2^{-|\iota_0|/2}
--   \sum_{m\in\mathbb{N}^2}2^{-|m|/2}
--   \sum_{b\in\mathcal B}G_{p_{b,m}(j),u_b}(v)
--   $$
--
--   holds with $C=C_{\text{Gaussian domination, combined},2}$.
--   The nonnegative series on the right converges for every $v\in\mathbb{R}^2$ and has finite $L^1$
--   norm.
--
--   See also `Auto.gaussDominationCase1`,
--   `Auto.gaussDominationCase2`,
--   `Auto.gaussDominationCase3`, and
--   `Auto.gaussDominationConstant`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L14181-L14201
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L14181-L14201

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric

theorem Auto.gaussianDominationCombined {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (i : Fin γ.k) :
    ∀ ι : MultiplierIndex γ,
      aux_GaussianDominationConclusion γ hkn i ι C_gaussianDominationCombined := by sorry
