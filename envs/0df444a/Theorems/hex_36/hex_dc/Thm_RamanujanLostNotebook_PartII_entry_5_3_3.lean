-- Prove2me | Theorems.hex_36.hex_dc.Thm_RamanujanLostNotebook_PartII_entry_5_3_3
-- name    : RamanujanLostNotebook.PartII.entry_5_3_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:50:57.771635+00:00
-- url     : https://prove2.me/theorems/36dc666b-5d9b-4b88-bb7e-5cbc6dedd7fa
-- title:
--   Squared odd Euler prefix and a theta quotient
-- statement:
--   Write (x;b)_n=∏_{k=0}^{n−1}(1−x b^k), (x;b)_∞=∏_{k≥0}(1−x b^k), f(u,v)=∑_{j∈ℤ}u^(j(j+1)/2)v^(j(j−1)/2), ψ(z)=∑_{n≥0}z^(n(n+1)/2), and E(z)=(z;z)_∞. For complex |q|<1, ∑_{n≥0}(q;q²)_n² q^(2n²)/(q²;q²)_(2n) converges absolutely to f(q,q²)/ψ(q).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.3.3, p. 102.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_5_3_3 (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => qPoch q (q ^ 2) n ^ 2 / qPoch (q ^ 2) (q ^ 2) (2 * n) * q ^ (2 * n ^ 2))
      (ramanujanTheta q (q ^ 2) / thetaPsi q) := by sorry
end RamanujanLostNotebook.PartII
