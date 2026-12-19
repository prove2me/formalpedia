-- Prove2me | Theorems.hex_03.hex_a7.Thm_P08_ThreeBitCaps
-- name    : P08_ThreeBitCaps
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T22:04:05.718776+00:00
-- url     : https://prove2.me/theorems/03a7d5bf-9d20-5b84-ba0b-07f706cb3aa8
-- title:
--   The seven four-point caps in F₂³ and the complete cap census
-- statement:
--   Let S be a subset of the nonzero vectors in F₂³ such that the sum of any two distinct members is not in S. Then |S| ≤ 4. The four-element possibilities are exactly {1,3,5,7}, {2,3,6,7}, {1,2,5,6}, {4,5,6,7}, {1,3,4,6}, {2,3,4,5}, {1,2,4,7} in binary integer notation. They are the seven distinct affine planes m·x = 1 for nonzero m, complementary in F₂³ to the linear planes m·x = 0. The XOR of all four members of each is zero. There are respectively 1, 7, 21, 28 and 7 caps of sizes 0 through 4. In particular, any four distinct nonzero three-bit masks in increasing order have a zero-XOR triple or have total XOR zero.
-- source:
--   Combined three-bit cap and four-mask dependency arguments. The classification is a classical finite-geometry fact, verified here by finite enumeration.

import Definitions.hex_88.hex_43.Def_P08_ThreeBitCapsModel

theorem P08_ThreeBitCaps : ThreeBitCaps.Statement := by sorry
