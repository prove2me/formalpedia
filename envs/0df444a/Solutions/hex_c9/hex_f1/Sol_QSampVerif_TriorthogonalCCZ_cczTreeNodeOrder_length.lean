-- Prove2me | solution 1 for QSampVerif.TriorthogonalCCZ.cczTreeNodeOrder_length
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-16T15:49:43.316877+00:00
-- url     : https://prove2.me/submissions/1c399e3a-9319-441b-a44c-0eee1c163b6a

/-
Source adapted from https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreeOrder.lean.
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_b1.hex_d5.Def_QSampVerif_CCZTreeAddresses
import Theorems.hex_f2.hex_7f.Thm_QSampVerif_TriorthogonalCCZ_cczTreeNodeOrder_nodes

set_option autoImplicit false
open QSampVerif.TriorthogonalCCZ

theorem solution (depth : ℕ) :
    (cczTreeNodeOrder depth).length = (14^depth-1)/13 := by
  have h := cczTreeNodeOrder_nodes depth
  omega
