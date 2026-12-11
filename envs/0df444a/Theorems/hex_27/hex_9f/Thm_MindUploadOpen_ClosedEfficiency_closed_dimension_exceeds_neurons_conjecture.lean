-- Prove2me | Theorems.hex_27.hex_9f.Thm_MindUploadOpen_ClosedEfficiency_closed_dimension_exceeds_neurons_conjecture
-- name    : MindUploadOpen.ClosedEfficiency.closed_dimension_exceeds_neurons_conjecture
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:39:40.016459+00:00
-- url     : https://prove2.me/theorems/279fca2c-016a-546f-ba63-12a52f129efc
-- title:
--   有限閉埋め込み次元がニューロン数を超えるという予想
-- statement:
--   空語を含むnニューロンのコードCで、最小閉凸実現次元が有限のdであり、n<dとなるものが存在するという予想です。
-- source:
--   R. Amzi Jeffs, Open, Closed, and Non-Degenerate Embedding Dimensions of Neural Codes, Discrete & Computational Geometry 71 (2024), 764-786, Conjecture 6.4, https://link.springer.com/article/10.1007/s00454-023-00512-1 ; arXiv:2111.01010v2 (2023-06-12). The source convention that every code contains the empty codeword is included explicitly. Closed realizability in a finite dimension is required.

import Definitions.hex_ec.hex_8c.Def_MOP_ClosedEfficiency

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SparseDimensions
open MindUploadOpen.ClosedEfficiency

theorem MindUploadOpen.ClosedEfficiency.closed_dimension_exceeds_neurons_conjecture :
    ∃ n d : ℕ, ∃ C : Code n, ∅ ∈ C ∧ n < d ∧ ClosedDimExactly n d C := by sorry
