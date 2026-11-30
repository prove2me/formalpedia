-- Prove2me | Theorems.hex_42.hex_5e.Thm_SumsDifferences_lamSup_le_closed_form
-- name    : SumsDifferences.lamSup_le_closed_form
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:20:28.498931+00:00
-- url     : https://prove2.me/theorems/425ea0e5-0927-421c-a7b9-a26343a11d9a
-- title:
--   Sums Differences: lam Sup le closed form
-- statement:
--   **`λ_* ≤ λ∞`** (proof of Corollary 1.3): the pair exponent is at most the entropic
--   exponent.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L203-L204
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaClosedFormBound.lean#L203-L204

module
public import Mathlib
public import Definitions.hex_ba.hex_62.Def_SumDifference_ThetaTwoCopyLemma
public import Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
public import Definitions.hex_8d.hex_b3.Def_SumDifference_ThetaMultiScaleCore
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences

theorem SumsDifferences.lamSup_le_closed_form : lamSup ≤ (9451 * exp 1 - 3286) / (5378 * exp 1 + 787) := by sorry
