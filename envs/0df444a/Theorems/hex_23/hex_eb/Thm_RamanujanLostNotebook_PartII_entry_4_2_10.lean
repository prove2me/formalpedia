-- Prove2me | Theorems.hex_23.hex_eb.Thm_RamanujanLostNotebook_PartII_entry_4_2_10
-- name    : RamanujanLostNotebook.PartII.entry_4_2_10
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T07:41:49.564187+00:00
-- url     : https://prove2.me/theorems/23eb7b6a-ab20-46ae-b08d-035f768e4a57
-- title:
--   Phi quotient at mixed bases
-- statement:
--   For all complex q with |q|<1. Write qPoch(x,r,n)=∏_{k=0}^{n-1}(1-xr^k); thetaPhi(z)=∑_{j∈ℤ}z^{j²}. The series over n≥0 with summand qPoch (-1) (q ^ 2) n * q ^ (n * (n + 1)) / qPoch q q (2 * n) converges absolutely with sum thetaPhi (q ^ 3) / thetaPhi (-(q ^ 2)). The denominator thetaPhi (-(q ^ 2)) is nonzero.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 4, Entry 4.2.10, p. 86.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi

namespace RamanujanLostNotebook.PartII
theorem entry_4_2_10 (q : ℂ) (hq : ‖q‖ < 1) :
    thetaPhi (-(q ^ 2)) ≠ 0 ∧
    HasSum (fun n : ℕ =>
      qPoch (-1) (q ^ 2) n * q ^ (n * (n + 1)) / qPoch q q (2 * n))
      (thetaPhi (q ^ 3) / thetaPhi (-(q ^ 2))) := by sorry
end RamanujanLostNotebook.PartII
