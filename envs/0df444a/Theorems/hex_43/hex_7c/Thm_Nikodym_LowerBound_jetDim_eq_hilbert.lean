-- Prove2me | Theorems.hex_43.hex_7c.Thm_Nikodym_LowerBound_jetDim_eq_hilbert
-- name    : Nikodym.LowerBound.jetDim_eq_hilbert
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:19.423979+00:00
-- url     : https://prove2.me/theorems/437c7f97-bb03-5378-aa18-e2f7ef30f2d4
-- title:
--   Lower Bound: jet Dim eq hilbert
-- statement:
--   Blueprint TR6: the jet dimension is the Hilbert function of the jet ideal at `r - 1`,
--   `jetDim I x r = hilbert (jetIdeal I x r) (r - 1)`. (The hypothesis `1 ≤ r` is part of the
--   blueprint statement; it is not needed for the proof.)
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L403-L406
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/BaseChange.lean#L403-L406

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

theorem Nikodym.LowerBound.jetDim_eq_hilbert (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) {r : ℕ}
    (_hr : 1 ≤ r) : jetDim I x r = hilbert (jetIdeal I x r) (r - 1) := by sorry
