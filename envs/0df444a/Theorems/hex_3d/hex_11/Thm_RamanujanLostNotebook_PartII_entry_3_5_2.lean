-- Prove2me | Theorems.hex_3d.hex_11.Thm_RamanujanLostNotebook_PartII_entry_3_5_2
-- name    : RamanujanLostNotebook.PartII.entry_3_5_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:30:37.49498+00:00
-- url     : https://prove2.me/theorems/3d11b05d-9a06-46b9-a0d4-b6ce879609c5
-- title:
--   Second Rogers–Ramanujan quintuple specialization
-- statement:
--   For complex q with |q|<1, all the displayed series converge absolutely and
--   $(({q}^{2};{q}^{2})_{\infty}\,\sum_{n\ge0}\frac{{q}^{n^2+n}}{(q;q)_{n}})=\sum_{z\in\mathbb Z}({-1}^{z}\,({q}^{15*z^2+4*z}+{q}^{15*z^2+14*z+3}))$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used. At q=0 both sides equal 1; the pre-compile audit reported zero endpoint residual at 80-digit arithmetic and maximum residual 4.22e-81 with minimum agreement 80.38 digits over its three nonzero samples.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.5.2, p. 68, eq. (3.5.3).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_3_5_2 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((q ^ (n^2+n)) / (qPoch q q (n)))) ∧
    Summable (fun z : ℤ => (((-1 : ℂ) ^ (z)) * ((q ^ (15*z^2+4*z)) + (q ^ (15*z^2+14*z+3))))) ∧
    ((qPochInf (q ^ (2)) (q ^ (2))) * (∑' n : ℕ, ((q ^ (n^2+n)) / (qPoch q q (n))))) =
      (∑' z : ℤ, (((-1 : ℂ) ^ (z)) * ((q ^ (15*z^2+4*z)) + (q ^ (15*z^2+14*z+3))))) := by sorry
end RamanujanLostNotebook.PartII
