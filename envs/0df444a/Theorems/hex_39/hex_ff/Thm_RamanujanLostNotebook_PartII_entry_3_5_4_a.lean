-- Prove2me | Theorems.hex_39.hex_ff.Thm_RamanujanLostNotebook_PartII_entry_3_5_4_a
-- name    : RamanujanLostNotebook.PartII.entry_3_5_4_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:30:36.381853+00:00
-- url     : https://prove2.me/theorems/39ff8c74-49d4-4840-a645-8c3361d067f7
-- title:
--   Modulus-seven theta representation 4a
-- statement:
--   For complex q with |q|<1, all the displayed series converge absolutely and
--   $\sum_{n\ge0}\frac{({-1}^{n}\,{q}^{n^2})}{(({q}^{4};{q}^{4})_{n}\,((-q);{q}^{2})_{n})}=\frac{(f({q}^{10},{q}^{11})-({q}^{1}\,f({q}^{4},{q}^{17})))}{({q}^{2};{q}^{2})_{\infty}}$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.5.4, p. 71, eq. (3.5.13).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_85.hex_5c.Def_RamanujanLostNotebook_PartII_shared_ramanujanTheta

namespace RamanujanLostNotebook.PartII
theorem entry_3_5_4_a (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ (n)) * (q ^ (n^2))) / ((qPoch (q ^ (4)) (q ^ (4)) (n)) * (qPoch (-q) (q ^ (2)) (n))))) ∧
    (∑' n : ℕ, ((((-1 : ℂ) ^ (n)) * (q ^ (n^2))) / ((qPoch (q ^ (4)) (q ^ (4)) (n)) * (qPoch (-q) (q ^ (2)) (n))))) =
      (((ramanujanTheta (q ^ (10)) (q ^ (11))) - ((q ^ (1)) * (ramanujanTheta (q ^ (4)) (q ^ (17))))) / (qPochInf (q ^ (2)) (q ^ (2)))) := by sorry
end RamanujanLostNotebook.PartII
