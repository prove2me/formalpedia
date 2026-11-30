-- Prove2me | Theorems.hex_29.hex_df.Thm_Nikodym_LowerBound_sum_jetDim_compl_add_sum_jetDim
-- name    : Nikodym.LowerBound.sum_jetDim_compl_add_sum_jetDim
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:41:01.579132+00:00
-- url     : https://prove2.me/theorems/29df1dfa-7954-4cb9-9784-445db29ee467
-- title:
--   Lower Bound: sum jet Dim compl add sum jet Dim
-- statement:
--   Blueprint G04: splitting the sum of the grid jet dimensions along `B₀`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/OmittedConditions.lean#L77-L80
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/OmittedConditions.lean#L77-L80

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ) (B₀ : Finset (Fin d → F)) (T : ℕ)
variable [DecidableEq (Fin d → F)]

theorem Nikodym.LowerBound.sum_jetDim_compl_add_sum_jetDim :
    ∑ x ∈ B₀ᶜ, jetDim I (liftPt x) r + ∑ b ∈ B₀, jetDim I (liftPt b) r =
      ∑ x : Fin d → F, jetDim I (liftPt x) r := by sorry
