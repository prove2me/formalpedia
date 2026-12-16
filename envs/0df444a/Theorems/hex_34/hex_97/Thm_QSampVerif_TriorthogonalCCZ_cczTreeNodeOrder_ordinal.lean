-- Prove2me | Theorems.hex_34.hex_97.Thm_QSampVerif_TriorthogonalCCZ_cczTreeNodeOrder_ordinal
-- name    : QSampVerif.TriorthogonalCCZ.cczTreeNodeOrder_ordinal
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-16T15:49:49.174484+00:00
-- url     : https://prove2.me/theorems/349714c1-a449-5483-893e-74cf5a243fa1
-- title:
--   Ordinal of an internal block in the CCZ distillation schedule
-- statement:
--   Let $N_d$ be the number of internal nodes of the complete 14-ary distillation tree of depth $d$. An internal vertex at level $h<d$ has a lexicographic index $i<14^h$ among vertices at that level. Its zero-based position in the bottom-up schedule is
--
--   $$N_d-N_{h+1}+i.$$
--
--   This identifies the exact index of the public data for the corresponding distillation block.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreeOrder.lean#L114-L174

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
import Theorems.hex_7d.hex_5c.Thm_QSampVerif_TriorthogonalCCZ_cczTreeNodeOrder_nodup

set_option autoImplicit false
open QSampVerif.TriorthogonalCCZ

theorem QSampVerif.TriorthogonalCCZ.cczTreeNodeOrder_ordinal {depth : ℕ} (node : CCZTreeNode depth) :
    (cczTreeNodeOrder depth).idxOf node =
      (cczTreeNodeOrder depth).length-(cczTreeNodeOrder (node.1.val+1)).length+node.2.val := by sorry
