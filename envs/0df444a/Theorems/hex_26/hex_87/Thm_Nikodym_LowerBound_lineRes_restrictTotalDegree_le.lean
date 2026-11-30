-- Prove2me | Theorems.hex_26.hex_87.Thm_Nikodym_LowerBound_lineRes_restrictTotalDegree_le
-- name    : Nikodym.LowerBound.lineRes_restrictTotalDegree_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:45:31.533631+00:00
-- url     : https://prove2.me/theorems/2687d678-d75a-44c6-a6da-a56c65d5fc09
-- title:
--   Lower Bound: line Res restrict Total Degree le
-- statement:
--   Blueprint F04: `res_{b,v} (P_{d,≤t}) ≤ K[T]_{<t+1}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L173-L178
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L173-L178

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem Nikodym.LowerBound.lineRes_restrictTotalDegree_le (t : ℕ) :
    (restrictTotalDegree (Fin d) K t).map (lineRes b v).toLinearMap ≤
      Polynomial.degreeLT K (t + 1) := by sorry
