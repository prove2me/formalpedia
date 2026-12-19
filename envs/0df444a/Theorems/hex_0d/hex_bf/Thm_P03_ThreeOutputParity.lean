-- Prove2me | Theorems.hex_0d.hex_bf.Thm_P03_ThreeOutputParity
-- name    : P03_ThreeOutputParity
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T21:37:40.448124+00:00
-- url     : https://prove2.me/theorems/0dbfb4af-32d0-5467-bca9-5d427df29100
-- title:
--   Sharp column count for three-bit parity weights at threshold 4k+1
-- statement:
--   For any multiset of three-bit columns, including optional zero columns, the weight of a mask is the number of columns whose binary dot product with it is one, counted with multiplicity. For every threshold, requiring all nonzero masks to meet it is equivalent to the seven explicit linear inequalities in the column counts. For every natural k, if all seven weights are at least 4k+1, the total number of columns is at least 7k+3. Taking k copies of each nonzero column plus one each of 001, 010 and 100 attains this bound. In particular the exact counts are 3 at threshold 1 and 17 at threshold 9.
-- source:
--   Three-output parity column argument, a special case of the classical Griesmer bound. The proof uses incidence sums and an explicit construction.

import Definitions.hex_34.hex_91.Def_P03_ThreeOutputParityModel

theorem P03_ThreeOutputParity : P13A.P03.Statement := by sorry
