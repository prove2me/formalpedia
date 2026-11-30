-- Prove2me | Theorems.hex_2d.hex_dd.Thm_hasDerivAt_of_sq_eq
-- name    : hasDerivAt_of_sq_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:15:45.101408+00:00
-- url     : https://prove2.me/theorems/2dddec05-a2ad-5939-8ea2-3192ca0489b7
-- title:
--   has Deriv At of sq eq: has Deriv At of sq eq
-- statement:
--   A continuous square root of a differentiable function is differentiable where it does
--   not vanish.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2273-L2291
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2273-L2291

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set

theorem hasDerivAt_of_sq_eq {g f : ℂ → ℂ} {z : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 z)
    (hg : ContinuousAt g z) (hsq : ∀ w ∈ U, g w ^ 2 = f w) (hf : DifferentiableAt ℂ f z)
    (hgz : g z ≠ 0) : HasDerivAt g (deriv f z / (2 * g z)) z := by sorry
