-- Prove2me | Theorems.hex_1e.hex_06.Thm_Nikodym_LowerBound_exists_sum_smul_map_coeffProj
-- name    : Nikodym.LowerBound.exists_sum_smul_map_coeffProj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:13.741126+00:00
-- url     : https://prove2.me/theorems/1e062228-0924-4df7-983a-b1e73c651091
-- title:
--   Lower Bound: exists sum smul map coeff Proj
-- statement:
--   Blueprint TR0: every `g' : P'` is a finite `K'`-combination
--   `∑ j ∈ s, b j • ι (coeffProj (b.coord j) g')` of base-changed polynomials, for any `K`-basis
--   `b` of `K'`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L168-L174
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L168-L174

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')

theorem Nikodym.LowerBound.exists_sum_smul_map_coeffProj {β : Type*} (b : Module.Basis β K K')
    (g' : MvPolynomial (Fin d) K') :
    ∃ s : Finset β, g' = ∑ j ∈ s, b j • ι (coeffProj (b.coord j) g') := by sorry
