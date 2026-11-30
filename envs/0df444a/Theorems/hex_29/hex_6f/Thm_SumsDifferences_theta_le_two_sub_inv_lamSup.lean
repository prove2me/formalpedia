-- Prove2me | Theorems.hex_29.hex_6f.Thm_SumsDifferences_theta_le_two_sub_inv_lamSup
-- name    : SumsDifferences.theta_le_two_sub_inv_lamSup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:00:47.360317+00:00
-- url     : https://prove2.me/theorems/296f108f-00e1-5260-bf5e-3ec5bd0db9f1
-- title:
--   Sums Differences: theta le two sub inv lam Sup
-- statement:
--   **Theorem 1.2, second statement**: `θ ≤ 2 − 1/λ_*`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaMultiScaleCore.lean#L302-L321
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaMultiScaleCore.lean#L302-L321

module
public import Mathlib
public import Definitions.hex_c1.hex_04.Def_SumDifference_ThetaLocalization
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumsDifferences

theorem SumsDifferences.theta_le_two_sub_inv_lamSup : theta ≤ 2 - 1 / lamSup := by sorry
