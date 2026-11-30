-- Prove2me | Theorems.hex_30.hex_8c.Thm_PaperI_Split_paperI_main_sharp
-- name    : PaperI.Split.paperI_main_sharp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:43:43.674482+00:00
-- url     : https://prove2.me/theorems/308ca734-4a64-5339-b182-959424565b31
-- title:
--   Split: paper I main sharp
-- statement:
--   **Paper I v1.1, sharpened.** `Φ ≤ n²/6 + n/2`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Sharp.lean#L74-L97
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/Sharp.lean#L74-L97

module
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open PaperI.Split
variable (G : Split)

theorem PaperI.Split.paperI_main_sharp : G.Phi ≤ (G.n : ℝ) ^ 2 / 6 + (G.n : ℝ) / 2 := by sorry
