-- Prove2me | Theorems.hex_26.hex_86.Thm_Nikodym_LowerBound_range_jetsLinearMap
-- name    : Nikodym.LowerBound.range_jetsLinearMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:06:32.397542+00:00
-- url     : https://prove2.me/theorems/268627ab-cd52-51bb-8f5f-42fb0b259bda
-- title:
--   Lower Bound: range jets Linear Map
-- statement:
--   Blueprint G02: the jet-collecting linear map has full range for pairwise distinct points.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L150-L152
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L150-L152

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {ι : Type*} (I : Ideal (MvPolynomial (Fin d) K)) (x : ι → Fin d → K) (r : ℕ)
variable {x}

theorem Nikodym.LowerBound.range_jetsLinearMap [Finite ι] (hx : Function.Injective x) :
    LinearMap.range (jetsLinearMap I x r) = ⊤ := by sorry
