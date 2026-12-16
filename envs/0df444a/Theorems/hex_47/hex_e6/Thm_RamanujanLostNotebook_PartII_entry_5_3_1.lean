-- Prove2me | Theorems.hex_47.hex_e6.Thm_RamanujanLostNotebook_PartII_entry_5_3_1
-- name    : RamanujanLostNotebook.PartII.entry_5_3_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:50:40.858764+00:00
-- url     : https://prove2.me/theorems/47e67983-b46b-44c1-a700-cb198d484bd3
-- title:
--   Parameterized quadratic theta quotient
-- statement:
--   Write (x;b)_n=∏_{k=0}^{n−1}(1−x b^k), (x;b)_∞=∏_{k≥0}(1−x b^k), f(u,v)=∑_{j∈ℤ}u^(j(j+1)/2)v^(j(j−1)/2), ψ(z)=∑_{n≥0}z^(n(n+1)/2), and E(z)=(z;z)_∞. For complex |q|<1 and a≠0, ∑_{n≥0}(−aq;q²)_n(−q/a;q²)_n q^(2n²)/(q²;q²)_(2n) converges absolutely to f(aq³,q³/a)/(q²;q²)_∞.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.3.1, p. 99, eq. (5.3.1).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta

namespace RamanujanLostNotebook.PartII
theorem entry_5_3_1 (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    HasSum (fun n : ℕ => qPoch (-a * q) (q ^ 2) n * qPoch (-q / a) (q ^ 2) n /
        qPoch (q ^ 2) (q ^ 2) (2 * n) * q ^ (2 * n ^ 2))
      (ramanujanTheta (a * q ^ 3) (q ^ 3 / a) / qPochInf (q ^ 2) (q ^ 2)) := by sorry
end RamanujanLostNotebook.PartII
