-- Prove2me | Theorems.hex_1a.hex_48.Thm_Nikodym_LowerBound_hilbert_gap_aux
-- name    : Nikodym.LowerBound.hilbert_gap_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:33:51.308628+00:00
-- url     : https://prove2.me/theorems/1a48f218-ea1a-5192-a6a3-7c452d2992e3
-- title:
--   Lower Bound: hilbert gap aux
-- statement:
--   Blueprint C03 (first step): for every ideal `I`, with `T = r (q - 1) - 1` and
--   `U = q (r - 1) + d (q - 1)`, one has `r * H_I(U) ≤ r * H_I(T) + 4 d² * H_I(T)`. This follows from
--   the normalized cumulative inequality H03 and the binomial-ratio estimate C02 after cancelling the
--   positive factor `(T + d).choose d`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Gap.lean#L40-L56
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Gap.lean#L40-L56

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_ef.hex_31.Def_Nikodym_LowerBound_Arithmetic_BinomialGap
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_b0.hex_0b.Def_Nikodym_LowerBound_Hilbert_Gap
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.hilbert_gap_aux (I : Ideal (MvPolynomial (Fin d) K)) (hd : 2 ≤ d) {q r : ℕ} (hq : 2 ≤ q)
    (hr : 8 * d ^ 2 ≤ r) (hrq : r ≤ q) :
    r * hilbert I (q * (r - 1) + d * (q - 1)) ≤
      r * hilbert I (r * (q - 1) - 1) + 4 * d ^ 2 * hilbert I (r * (q - 1) - 1) := by sorry
