-- Prove2me | Theorems.hex_43.hex_5a.Thm_Nikodym_LowerBound_totalDegree_map
-- name    : Nikodym.LowerBound.totalDegree_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:31:58.359319+00:00
-- url     : https://prove2.me/theorems/435a3e07-895b-515d-bf0a-613c543a7da5
-- title:
--   Lower Bound: total Degree map
-- statement:
--   Blueprint TR1: `ι` preserves the total degree.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L217-L218
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L217-L218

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

theorem Nikodym.LowerBound.totalDegree_map (f : MvPolynomial (Fin d) K) : (ι f).totalDegree = f.totalDegree := by sorry
