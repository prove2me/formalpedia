-- Prove2me | Theorems.hex_04.hex_1e.Thm_RamanujanLostNotebook_PartII_entry_3_6_2
-- name    : RamanujanLostNotebook.PartII.entry_3_6_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:30:38.445984+00:00
-- url     : https://prove2.me/theorems/041e39b7-1042-4dbd-892f-cfc248794dec
-- title:
--   Companion parity decomposition with odd factors
-- statement:
--   For complex q with |q|<1, all the displayed series converge absolutely and
--   $(({q}^{4};{q}^{4})_{\infty}\,\sum_{n\ge0}\frac{{q}^{n*(n+1)/2}}{({q}^{2};{q}^{2})_{n}})=(\sum_{n\ge0}(((-q);{q}^{2})_{n}\,{q}^{n^2+n})+\sum_{n\ge0}\frac{{q}^{2*n^2+3*n+1}}{((-q);{q}^{2})_{n+1}})$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.6.2, p. 75, eq. (3.6.2).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_3_6_2 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((q ^ (n*(n+1)/2)) / (qPoch (q ^ (2)) (q ^ (2)) (n)))) ∧
    Summable (fun n : ℕ => ((qPoch (-q) (q ^ (2)) (n)) * (q ^ (n^2+n)))) ∧
    Summable (fun n : ℕ => ((q ^ (2*n^2+3*n+1)) / (qPoch (-q) (q ^ (2)) (n+1)))) ∧
    ((qPochInf (q ^ (4)) (q ^ (4))) * (∑' n : ℕ, ((q ^ (n*(n+1)/2)) / (qPoch (q ^ (2)) (q ^ (2)) (n))))) =
      ((∑' n : ℕ, ((qPoch (-q) (q ^ (2)) (n)) * (q ^ (n^2+n)))) + (∑' n : ℕ, ((q ^ (2*n^2+3*n+1)) / (qPoch (-q) (q ^ (2)) (n+1))))) := by sorry
end RamanujanLostNotebook.PartII
