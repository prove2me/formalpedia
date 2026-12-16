-- Prove2me | Theorems.hex_0d.hex_60.Thm_RamanujanLostNotebook_PartII_entry_3_6_6
-- name    : RamanujanLostNotebook.PartII.entry_3_6_6
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:30:53.646979+00:00
-- url     : https://prove2.me/theorems/0d60a271-fd66-445b-b329-70bd621a61d9
-- title:
--   Theta quotient and a quadratic Pochhammer series
-- statement:
--   For complex q with |q|<1, all the displayed series converge absolutely and
--   $\sum_{n\ge0}\frac{(((-q);{q}^{2})_{n}\,{q}^{n^2})}{((-{q}^{4});{q}^{4})_{n}}=(\frac{\sum_{n\ge0}\frac{(({-1}^{n}\,(q;{q}^{2})_{n})\,{q}^{n^2})}{{((-{q}^{2});{q}^{2})_{n}}^{2}}}{2}+\frac{{\varphi(q)}^{2}}{(2\,\psi(q))})$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.6.6, p. 78, eq. (3.6.9).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_6d.hex_49.Def_RamanujanLostNotebook_PartII_shared_thetaPsi

namespace RamanujanLostNotebook.PartII
theorem entry_3_6_6 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((qPoch (-q) (q ^ (2)) (n)) * (q ^ (n^2))) / (qPoch (-(q ^ (4))) (q ^ (4)) (n)))) ∧
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ (n)) * (qPoch q (q ^ (2)) (n))) * (q ^ (n^2))) / ((qPoch (-(q ^ (2))) (q ^ (2)) (n)) ^ (2)))) ∧
    (∑' n : ℕ, (((qPoch (-q) (q ^ (2)) (n)) * (q ^ (n^2))) / (qPoch (-(q ^ (4))) (q ^ (4)) (n)))) =
      (((∑' n : ℕ, (((((-1 : ℂ) ^ (n)) * (qPoch q (q ^ (2)) (n))) * (q ^ (n^2))) / ((qPoch (-(q ^ (2))) (q ^ (2)) (n)) ^ (2)))) / (2 : ℂ)) + (((thetaPhi q) ^ (2)) / ((2 : ℂ) * (thetaPsi q)))) := by sorry
end RamanujanLostNotebook.PartII
