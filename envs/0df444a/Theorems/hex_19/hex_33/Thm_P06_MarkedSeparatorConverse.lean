-- Prove2me | Theorems.hex_19.hex_33.Thm_P06_MarkedSeparatorConverse
-- name    : P06_MarkedSeparatorConverse
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T20:30:02.165773+00:00
-- url     : https://prove2.me/theorems/1933fd7a-97f4-54c3-8a23-c3adc16cf37d
-- title:
--   Marked separators of size at most s imply treewidth at most 4s
-- statement:
--   Let G be a finite simple graph and s a natural number. Suppose that for every marked vertex subset U there is a partition of all vertices into L, S, R with no edge from L to R, |S| ≤ s, 3|L ∩ U| ≤ 2|U| and 3|R ∩ U| ≤ 2|U|. Then G has a finite tree decomposition of width at most 4s, with vertex and edge coverage and running intersection.
-- source:
--   Recursive boundary-bag construction using marked separators and finite tree gluing.

import Definitions.hex_d6.hex_2b.Def_P06_MarkedSeparatorConverseModel

theorem P06_MarkedSeparatorConverse : TreewidthEncoding.MarkedConverse.Statement := by sorry
