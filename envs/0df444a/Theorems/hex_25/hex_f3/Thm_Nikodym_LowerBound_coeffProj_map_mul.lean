-- Prove2me | Theorems.hex_25.hex_f3.Thm_Nikodym_LowerBound_coeffProj_map_mul
-- name    : Nikodym.LowerBound.coeffProj_map_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:31:28.124899+00:00
-- url     : https://prove2.me/theorems/25f31fcc-2488-56d4-9621-dc9eef058b45
-- title:
--   Lower Bound: coeff Proj map mul
-- statement:
--   Blueprint TR0: `coeffProj π` is `P`-linear: `coeffProj π (ι f * g') = f * coeffProj π g'`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L97-L104
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L97-L104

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

theorem Nikodym.LowerBound.coeffProj_map_mul (π : K' →ₗ[K] K) (f : MvPolynomial (Fin d) K)
    (g' : MvPolynomial (Fin d) K') :
    coeffProj π (ι f * g') = f * coeffProj π g' := by sorry
