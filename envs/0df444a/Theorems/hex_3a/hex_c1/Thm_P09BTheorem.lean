-- Prove2me | Theorems.hex_3a.hex_c1.Thm_P09BTheorem
-- name    : P09BTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T00:26:25.264329+00:00
-- url     : https://prove2.me/theorems/3ac17035-8a87-579f-8555-b3ec7a691fba
-- title:
--   Rank-sensitive OBDD width under affine substitution
-- statement:
--   Let an ordered binary decision diagram in the old bit order have width W. Substitute affine functions of the new inputs over the binary field. After each new bit consume the longest old prefix independent of the unread bits. If at every cut the matrix from the already read bits to the unconsumed old positions has rank at most r, the pulled-back function has a diagram in the given new order of width at most W·2^r.
-- source:
--   P09, affine pullback, 20261206T132815Z.

import Definitions.hex_bc.hex_29.Def_P09BResult

theorem P09BTheorem : RankPullback.Transfer := by sorry
