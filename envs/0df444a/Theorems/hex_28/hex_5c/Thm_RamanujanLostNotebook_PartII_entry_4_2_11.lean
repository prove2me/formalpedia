-- Prove2me | Theorems.hex_28.hex_5c.Thm_RamanujanLostNotebook_PartII_entry_4_2_11
-- name    : RamanujanLostNotebook.PartII.entry_4_2_11
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:41:46.298681+00:00
-- url     : https://prove2.me/theorems/285c73a9-1274-4c32-bc32-e3c4e0d5a70f
-- title:
--   General theta over psi
-- statement:
--   For all complex q with |q|<1. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); thetaPsi(z)=∑_{j≥0}z^{j(j+1)/2}; ramanujanTheta(x,y)=∑_{j∈ℤ}x^{j(j+1)/2}y^{j(j-1)/2}. The series over n≥0 with summand (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n * (n + 2)) / qPoch (q ^ 4) (q ^ 4) n converges absolutely with sum ramanujanTheta q (q ^ 5) / thetaPsi q. The denominator thetaPsi q is nonzero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.11, p. 87.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_4_2_11 (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPsi q ≠ 0 ∧
    HasSum (fun n : ℕ =>
      (-1 : ℂ) ^ n * qPoch q (q ^ 2) n * q ^ (n * (n + 2)) / qPoch (q ^ 4) (q ^ 4) n)
      (ramanujanTheta q (q ^ 5) / thetaPsi q) := by sorry
end RamanujanLostNotebook.PartII
