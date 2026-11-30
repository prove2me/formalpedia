-- Prove2me | Theorems.hex_22.hex_d6.Thm_Nikodym_LowerBound_lineForm_mem_lineIdeal
-- name    : Nikodym.LowerBound.lineForm_mem_lineIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:46:48.38843+00:00
-- url     : https://prove2.me/theorems/22d69273-0d61-5f57-b7c7-75bf5f9f6c63
-- title:
--   Lower Bound: line Form mem line Ideal
-- statement:
--   Blueprint F04: the polynomials `v i • (X j - b j) - v j • (X i - b i)` lie in `λ_{b,v}`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L287-L291
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L287-L291

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)

theorem Nikodym.LowerBound.lineForm_mem_lineIdeal (i j : Fin d) :
    C (v i) * (X j - C (b j)) - C (v j) * (X i - C (b i)) ∈ lineIdeal b v := by sorry
