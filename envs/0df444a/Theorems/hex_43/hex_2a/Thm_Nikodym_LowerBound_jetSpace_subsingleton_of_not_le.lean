-- Prove2me | Theorems.hex_43.hex_2a.Thm_Nikodym_LowerBound_jetSpace_subsingleton_of_not_le
-- name    : Nikodym.LowerBound.jetSpace_subsingleton_of_not_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:22:38.936135+00:00
-- url     : https://prove2.me/theorems/432a9ade-f06f-5446-a1d0-d937e8b6a250
-- title:
--   Lower Bound: jet Space subsingleton of not le
-- statement:
--   Blueprint F03: if `I ⊄ 𝔪ₓ`, then the jet space `Q_{I,x}(r)` is zero.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L361-L363
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L361-L363

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)

theorem Nikodym.LowerBound.jetSpace_subsingleton_of_not_le {I : Ideal (MvPolynomial (Fin d) K)} {x : Fin d → K}
    (h : ¬ I ≤ pointIdeal x) (r : ℕ) : Subsingleton (JetSpace I x r) := by sorry
