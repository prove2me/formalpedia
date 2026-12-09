-- Prove2me | Theorems.hex_0b.hex_63.Thm_RamanujanLostNotebook_PartI_theorem_4_2_2_e
-- name    : RamanujanLostNotebook.PartI.theorem_4_2_2_e
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:50.202249+00:00
-- url     : https://prove2.me/theorems/0b63e6df-1738-494b-9ce6-3f8a9f1bdfc7
-- title:
--   Partition interpretation for u, residue 4
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. B_{k,a}(t) counts partitions of the integer t into decreasing positive parts b_i with b_i−b_{i+k−1}≥2 and at most a−1 ones; it is zero for t<0 and counts the empty partition at t=0. For every natural n, u_{5n+4}=−(B_{37,26}(n−0)+B_{37,1}(n−8)).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Theorem 4.2.2, p. 113, eq. (4.2.30).

import Mathlib
import Definitions.hex_b1.hex_3a.Def_RamanujanLostNotebook_PartI_ch04_ch04B
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U

namespace RamanujanLostNotebook.PartI
theorem theorem_4_2_2_e (n : ℕ) :
    ch04U (5 * n + 4) = -(ch04B 37 26 ((n : ℤ) - 0) + ch04B 37 1 ((n : ℤ) - 8)) := by sorry
end RamanujanLostNotebook.PartI
