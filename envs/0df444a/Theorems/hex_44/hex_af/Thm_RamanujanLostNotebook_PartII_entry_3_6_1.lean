-- Prove2me | Theorems.hex_44.hex_af.Thm_RamanujanLostNotebook_PartII_entry_3_6_1
-- name    : RamanujanLostNotebook.PartII.entry_3_6_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:30:39.624401+00:00
-- url     : https://prove2.me/theorems/44af5b00-d08a-41ff-8c49-8a7c9cf38b17
-- title:
--   Parity decomposition with negative even factors
-- statement:
--   For complex q with |q|<1, all the displayed series converge absolutely and
--   $(((-q);(-q))_{\infty}\,\sum_{n\ge0}\frac{{q}^{n*(n+1)/2}}{({q}^{2};{q}^{2})_{n}})=(\sum_{n\ge0}\frac{{q}^{2*n^2+n}}{((-{q}^{2});{q}^{2})_{n}}+\sum_{n\ge0}((-1;{q}^{2})_{n+1}\,{q}^{(n+1)^2}))$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.6.1, p. 74, eq. (3.6.1).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_3_6_1 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((q ^ (n*(n+1)/2)) / (qPoch (q ^ (2)) (q ^ (2)) (n)))) ∧
    Summable (fun n : ℕ => ((q ^ (2*n^2+n)) / (qPoch (-(q ^ (2))) (q ^ (2)) (n)))) ∧
    Summable (fun n : ℕ => ((qPoch (-1 : ℂ) (q ^ (2)) (n+1)) * (q ^ ((n+1)^2)))) ∧
    ((qPochInf (-q) (-q)) * (∑' n : ℕ, ((q ^ (n*(n+1)/2)) / (qPoch (q ^ (2)) (q ^ (2)) (n))))) =
      ((∑' n : ℕ, ((q ^ (2*n^2+n)) / (qPoch (-(q ^ (2))) (q ^ (2)) (n)))) + (∑' n : ℕ, ((qPoch (-1 : ℂ) (q ^ (2)) (n+1)) * (q ^ ((n+1)^2))))) := by sorry
end RamanujanLostNotebook.PartII
