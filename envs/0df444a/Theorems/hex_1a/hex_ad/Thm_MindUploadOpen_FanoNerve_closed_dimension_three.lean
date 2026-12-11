-- Prove2me | Theorems.hex_1a.hex_ad.Thm_MindUploadOpen_FanoNerve_closed_dimension_three
-- name    : MindUploadOpen.FanoNerve.closed_dimension_three
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T16:32:26.703461+00:00
-- url     : https://prove2.me/theorems/1aad6d28-a173-5126-acfe-78333fa60db7
-- title:
--   Known closed dimension 3 of the Fano code
-- statement:
--   The specified Fano code has a closed convex realization in dimension three, and no closed convex realization in dimension two.
-- source:
--   R. Amzi Jeffs, Henry Siegel, David Staudinger, Yiqing Wang, Embedding dimension gaps in sparse codes, arXiv:2309.14862v1 (2023-09-26), https://arxiv.org/html/2309.14862v1 ; published in Involve 19 (2026), 405-422. Section 3 construction and Theorem 8. Both assertions refer to the exact code, not only its nerve.

import Mathlib
import Definitions.hex_c5.hex_af.Def_MOP_UnitDistanceColoring
import Definitions.hex_ec.hex_20.Def_MOP_FanoComplex
open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions MindUploadOpen.FanoNerve

theorem MindUploadOpen.FanoNerve.closed_dimension_three :
    ClosedConvexIn 7 3 fanoCode ∧ ¬ ClosedConvexIn 7 2 fanoCode := by sorry
