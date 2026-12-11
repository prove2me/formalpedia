-- Prove2me | Theorems.hex_0f.hex_86.Thm_MindUploadOpen_SparseDimensions_two_sparse_classification
-- name    : MindUploadOpen.SparseDimensions.two_sparse_classification
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:37:58.99462+00:00
-- url     : https://prove2.me/theorems/0f86b8fe-27e6-5e62-bd93-3ca41f6511cf
-- title:
--   二スパース神経コードの既知の特徴づけ
-- statement:
--   空語を含む二スパースコードは、開凸実現を持つことと交わり完備であることが同値です。開凸実現を持つ場合、開凸・閉凸の双方に三次元実現が存在します。
-- source:
--   Jeffs, Omar, Suaysom, Wachtel, Youngs, Sparse neural codes and convexity, Involve 12(5) (2019), 737-754, Theorem 1.3 and Lemma 2.6, https://msp.org/involve/2019/12-5/involve-v12-n5-p02-p.pdf . Known results.

import Definitions.hex_61.hex_92.Def_MOP_SparseDimensions

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SparseDimensions

theorem MindUploadOpen.SparseDimensions.two_sparse_classification
    (n : ℕ) (C : Code n) (hEmpty : ∅ ∈ C) (hSparse : Sparse 2 C) :
    (OpenConvex n C ↔ IntersectionComplete C) ∧
      (OpenConvex n C → OpenConvexIn n 3 C ∧ ClosedConvexIn n 3 C) := by sorry
