-- Prove2me | Theorems.hex_41.hex_55.Thm_Nikodym_LowerBound_map_eq_top_iff
-- name    : Nikodym.LowerBound.map_eq_top_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:46.494237+00:00
-- url     : https://prove2.me/theorems/41559943-5c0a-53d5-bdc7-5e4d8984119a
-- title:
--   Lower Bound: map eq top iff
-- statement:
--   Blueprint TR1: `I.map ι = ⊤ ↔ I = ⊤`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L208-L210
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L208-L210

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

theorem Nikodym.LowerBound.map_eq_top_iff (I : Ideal (MvPolynomial (Fin d) K)) : I.map ι = ⊤ ↔ I = ⊤ := by sorry
