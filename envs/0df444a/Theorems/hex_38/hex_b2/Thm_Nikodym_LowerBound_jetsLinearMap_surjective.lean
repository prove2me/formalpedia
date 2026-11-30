-- Prove2me | Theorems.hex_38.hex_b2.Thm_Nikodym_LowerBound_jetsLinearMap_surjective
-- name    : Nikodym.LowerBound.jetsLinearMap_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:31:51.855484+00:00
-- url     : https://prove2.me/theorems/38b22afa-d2cc-5c5e-9b0b-d1b413e36e16
-- title:
--   Lower Bound: jets Linear Map surjective
-- statement:
--   Blueprint G02: the jet-collecting linear map is surjective for pairwise distinct points.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L143-L147
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/CRT.lean#L143-L147

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {ι : Type*} (I : Ideal (MvPolynomial (Fin d) K)) (x : ι → Fin d → K) (r : ℕ)
variable {x}

theorem Nikodym.LowerBound.jetsLinearMap_surjective [Finite ι] (hx : Function.Injective x) :
    Function.Surjective (jetsLinearMap I x r) := by sorry
