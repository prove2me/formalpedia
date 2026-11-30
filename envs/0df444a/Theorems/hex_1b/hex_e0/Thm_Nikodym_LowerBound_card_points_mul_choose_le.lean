-- Prove2me | Theorems.hex_1b.hex_e0.Thm_Nikodym_LowerBound_card_points_mul_choose_le
-- name    : Nikodym.LowerBound.card_points_mul_choose_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:40:49.84234+00:00
-- url     : https://prove2.me/theorems/1be041be-378f-44c3-9096-2afee4ed7fce
-- title:
--   Lower Bound: card points mul choose le
-- statement:
--   Blueprint C01: for every `r ≥ 1`, with `N` the number of grid points `x ∈ F^d` on `I`,
--   `k = quotDim I`, `Δ = degree I` and `U = q (r - 1) + d (q - 1)`,
--   `N * (r + k - 1).choose k ≤ Δ * (U + k).choose k`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Points.lean#L72-L87
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Counting/Points.lean#L72-L87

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

theorem Nikodym.LowerBound.card_points_mul_choose_le {r : ℕ} (hr : 1 ≤ r) :
    #(univ.filter fun x : Fin d → F ↦ I ≤ pointIdeal (liftPt x)) *
        (r + quotDim I - 1).choose (quotDim I) ≤
      degree I *
        (Fintype.card F * (r - 1) + d * (Fintype.card F - 1) + quotDim I).choose (quotDim I) := by sorry
