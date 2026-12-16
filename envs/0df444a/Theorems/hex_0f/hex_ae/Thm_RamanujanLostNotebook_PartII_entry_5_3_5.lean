-- Prove2me | Theorems.hex_0f.hex_ae.Thm_RamanujanLostNotebook_PartII_entry_5_3_5
-- name    : RamanujanLostNotebook.PartII.entry_5_3_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:53:01.252757+00:00
-- url     : https://prove2.me/theorems/0faee9a1-c175-4ebb-ad06-626690a5e6e0
-- title:
--   Parameterized theta quotient with odd Euler denominator
-- statement:
--   Write (x;b)_n=∏_{k=0}^{n−1}(1−x b^k), (x;b)_∞=∏_{k≥0}(1−x b^k), f(u,v)=∑_{j∈ℤ}u^(j(j+1)/2)v^(j(j−1)/2), ψ(z)=∑_{n≥0}z^(n(n+1)/2), and E(z)=(z;z)_∞. For complex |q|<1 and a≠0, ∑_{n≥0}(−aq;q²)_n(−q/a;q²)_n q^(n²)/((q;q²)_n(q⁴;q⁴)_n) converges absolutely to f(aq²,q²/a)/ψ(−q).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.3.5, p. 103.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_5_3_5 (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    HasSum (fun n : ℕ => qPoch (-a * q) (q ^ 2) n * qPoch (-q / a) (q ^ 2) n /
        (qPoch q (q ^ 2) n * qPoch (q ^ 4) (q ^ 4) n) * q ^ (n ^ 2))
      (ramanujanTheta (a * q ^ 2) (q ^ 2 / a) / thetaPsi (-q)) := by sorry
end RamanujanLostNotebook.PartII
