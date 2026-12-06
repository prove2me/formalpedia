-- Prove2me | Theorems.hex_2c.hex_27.Thm_RamanujanLostNotebook_PartI_entry_11_3_3
-- name    : RamanujanLostNotebook.PartI.entry_11_3_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:30:19.236453+00:00
-- url     : https://prove2.me/theorems/2c278865-1738-4785-bf41-7fb2c66aac65
-- title:
--   Rogers–Ramanujan–Slater series identity (11.3.6)
-- statement:
--   Write (a;b)_m=∏_{k=0}^{m-1}(1-ab^k) and (a;b)_∞=∏_{k≥0}(1-ab^k). G(u)=∑_{m≥0}u^{m²}/(u;u)_m, H(u)=∑_{m≥0}u^{m²+m}/(u;u)_m, phi(u)=∑_{k∈ℤ}u^{k²}, and f(a,b)=∑_{k∈ℤ}a^{k(k+1)/2}b^{k(k-1)/2}. For every complex q with |q|<1, ∑ (-q²;q²)_n q^n/(q;q)_{2n+1}=f(-q²,-q^{10})/phi(-q). All unilateral sums start at n=0, both sides converge absolutely, and all displayed denominators are nonzero. Differs from the printed source: we make the implicit analytic domain |q|<1 explicit, require absolute convergence in the conclusion via HasSum, and assert all displayed denominators are nonzero; these semantic conditions are our additions, with no change to the formula.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make the implicit analytic domain |q|<1 explicit, require absolute convergence in the conclusion via HasSum, and assert all displayed denominators are nonzero; these semantic conditions are our additions, with no change to the formula.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.3.3, p. 254, eq. (11.3.6).

import Mathlib
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_11_3_3 (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch q q (2 * n + 1) ≠ 0) ∧
    thetaPhi (-q) ≠ 0 ∧
    HasSum (fun n : ℕ => qPoch (-(q ^ 2)) (q ^ 2) n * q ^ n / qPoch q q (2 * n + 1))
      (ramanujanTheta (-(q ^ 2)) (-(q ^ 10)) / thetaPhi (-q)) := by sorry
end RamanujanLostNotebook.PartI
