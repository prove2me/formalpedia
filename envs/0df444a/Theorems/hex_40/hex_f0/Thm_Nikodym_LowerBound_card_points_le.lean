-- Prove2me | Theorems.hex_40.hex_f0.Thm_Nikodym_LowerBound_card_points_le
-- name    : Nikodym.LowerBound.card_points_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:01.554617+00:00
-- url     : https://prove2.me/theorems/40f0b796-b4a5-5d31-81be-0ead95d25770
-- title:
--   Lower Bound: card points le
-- statement:
--   Blueprint C01: the number of grid points `x ∈ F^d` on a prime `I` of quotient dimension `k`
--   and degree `Δ` is at most `Δ q ^ k`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Points.lean#L112-L135
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Points.lean#L112-L135

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Definitions.hex_69.hex_24.Def_Nikodym_LowerBound_Counting_Points
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Filter Topology
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (H : AlgebraInterface K d) {I : Ideal (MvPolynomial (Fin d) K)} (hI : I.IsPrime)
variable [DecidablePred fun x : Fin d → F ↦ I ≤ pointIdeal (liftPt x)]
include H hI

theorem Nikodym.LowerBound.card_points_le :
    #(univ.filter fun x : Fin d → F ↦ I ≤ pointIdeal (liftPt x)) ≤
      degree I * Fintype.card F ^ quotDim I := by sorry
