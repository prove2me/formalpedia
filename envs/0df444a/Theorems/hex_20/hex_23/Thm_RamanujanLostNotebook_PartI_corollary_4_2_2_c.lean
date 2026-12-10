-- Prove2me | Theorems.hex_20.hex_23.Thm_RamanujanLostNotebook_PartI_corollary_4_2_2_c
-- name    : RamanujanLostNotebook.PartI.corollary_4_2_2_c
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:01:57.408621+00:00
-- url     : https://prove2.me/theorems/20232e12-5315-4ad1-8082-37be5b16d59c
-- title:
--   Zero u coefficient at index 13
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. The coefficient u_13 is zero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.2, p. 113.

import Mathlib
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U

namespace RamanujanLostNotebook.PartI
theorem corollary_4_2_2_c  :
    ch04U 13 = 0 := by sorry
end RamanujanLostNotebook.PartI
