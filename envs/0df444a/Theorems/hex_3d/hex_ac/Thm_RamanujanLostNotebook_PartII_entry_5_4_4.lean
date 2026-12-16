-- Prove2me | Theorems.hex_3d.hex_ac.Thm_RamanujanLostNotebook_PartII_entry_5_4_4
-- name    : RamanujanLostNotebook.PartII.entry_5_4_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:51:11.241655+00:00
-- url     : https://prove2.me/theorems/3dac6c54-ee2c-42a4-98d7-0863cfd80cde
-- title:
--   Laurent partial theta identity
-- statement:
--   Write (x;b)_n=∏_{k=0}^{n−1}(1−x b^k), (x;b)_∞=∏_{k≥0}(1−x b^k), f(u,v)=∑_{j∈ℤ}u^(j(j+1)/2)v^(j(j−1)/2), ψ(z)=∑_{n≥0}z^(n(n+1)/2), and E(z)=(z;z)_∞. For complex |q|<1 and a≠0, the row (aq;q²)_n(q/a;q²)_n q^n/(−q;q)_(2n+1) is absolutely summable. The series ∑_{n≥0}(−1)^n(a^n+a^(−n−1))q^(n²+n) converges absolutely to (1+1/a) times the sum of that row, exactly as (5.4.7). The source permits a=−1 and this endpoint is retained.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.4.4, p. 110, eq. (5.4.7).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch

namespace RamanujanLostNotebook.PartII
theorem entry_5_4_4 (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    Summable (fun n : ℕ => qPoch (a * q) (q ^ 2) n * qPoch (q / a) (q ^ 2) n /
        qPoch (-q) q (2 * n + 1) * q ^ n) ∧
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * (a ^ n + (a⁻¹) ^ (n + 1)) * q ^ (n ^ 2 + n))
      ((1 + a⁻¹) * ∑' n : ℕ, qPoch (a * q) (q ^ 2) n * qPoch (q / a) (q ^ 2) n /
        qPoch (-q) q (2 * n + 1) * q ^ n) := by sorry
end RamanujanLostNotebook.PartII
