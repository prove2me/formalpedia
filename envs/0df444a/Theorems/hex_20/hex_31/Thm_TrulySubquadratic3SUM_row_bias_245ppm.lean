-- Prove2me | Theorems.hex_20.hex_31.Thm_TrulySubquadratic3SUM_row_bias_245ppm
-- name    : TrulySubquadratic3SUM.row_bias_245ppm
-- status  : Open
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:12:46.760293+00:00
-- url     : https://prove2.me/theorems/2031221d-1823-59f9-9d3a-aee018f914bf
-- title:
--   Deterministic integer 3SUM at the 245 ppm row-bias exponent
-- statement:
--   Verify the stronger 245 ppm row-bias bound for integer 3SUM in the shared word-RAM model, with exponent 1.81898961234. The original implementation and the modified exponent must be distinguished. The supporting Lean project still needs to be ported to Prove2Me.
-- source:
--   Supporting goal for https://prove2.me/theorems/d6ef49a8-f9f6-5407-a594-7a68b999d5bb . The 245 ppm refinement of Luka Spinoti and Tao He’s 3SUM construction, building on Yilin Liu and the word-RAM formalization credited upstream. https://github.com/LSpinoti/3sum-bound/tree/ed5aa45c3e3636a1e04d7ddba72863fae1351e86 . The upstream version has a different exponent.

import Definitions.hex_ee.hex_b1.Def_TrulySubcubicAPSP_SourceSpecification

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem TrulySubquadratic3SUM.row_bias_245ppm :
    EndStatement.ThreeSum.SolvedInTime ((90949480617 : Rat) / 50000000000) := by sorry
