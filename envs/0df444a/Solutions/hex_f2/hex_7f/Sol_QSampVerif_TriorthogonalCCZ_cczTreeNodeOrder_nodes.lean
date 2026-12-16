-- Prove2me | solution 1 for QSampVerif.TriorthogonalCCZ.cczTreeNodeOrder_nodes
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-16T15:30:30.797617+00:00
-- url     : https://prove2.me/submissions/8069cbd7-4516-4ff6-be76-f32f0be03ead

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

set_option autoImplicit false
open QSampVerif.TriorthogonalCCZ

theorem solution (depth : ℕ) : 13 * (cczTreeNodeOrder depth).length + 1 = 14^depth := by
  rw [cczTreeNodeOrder_length_sum]
  induction depth with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc,pow_succ]
    change 13 * ((∑ i : Fin d, 14^i.val) + 14^d) + 1 = 14^d * 14
    omega
