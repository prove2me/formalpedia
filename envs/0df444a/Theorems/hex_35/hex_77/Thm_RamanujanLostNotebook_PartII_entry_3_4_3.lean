-- Prove2me | Theorems.hex_35.hex_77.Thm_RamanujanLostNotebook_PartII_entry_3_4_3
-- name    : RamanujanLostNotebook.PartII.entry_3_4_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:30:44.764113+00:00
-- url     : https://prove2.me/theorems/35774a40-5e2e-4063-badd-cd0224313c5f
-- title:
--   Derivative limit of the even companion
-- statement:
--   For complex q with |q|<1, all the displayed series converge absolutely and
--   $(\sum_{n\ge0}(\frac{({-1}^{n}\,(q;{q}^{2})_{n})}{((-q);q)_{2*n}}\,{q}^{n^2})+(2\,\sum_{n\ge0}(\frac{((-q);q)_{2*n+1}}{(q;{q}^{2})_{n+1}}\,{q}^{n+1})))=(\frac{((-q);{q}^{2})_{\infty}}{\varphi((-{q}^{2}))}\,((1+(6\,\sum_{n\ge0}\frac{{q}^{6*n+2}}{(1-{q}^{6*n+2})}))-(6\,\sum_{n\ge0}\frac{{q}^{6*n+4}}{(1-{q}^{6*n+4})})))$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.4.3, p. 64, eq. (3.4.6).

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi

namespace RamanujanLostNotebook.PartII
theorem entry_3_4_3 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((((-1 : ℂ) ^ (n)) * (qPoch q (q ^ (2)) (n))) / (qPoch (-q) q (2*n))) * (q ^ (n^2)))) ∧
    Summable (fun n : ℕ => (((qPoch (-q) q (2*n+1)) / (qPoch q (q ^ (2)) (n+1))) * (q ^ (n+1)))) ∧
    Summable (fun n : ℕ => ((q ^ (6*n+2)) / ((1 : ℂ) - (q ^ (6*n+2))))) ∧
    Summable (fun n : ℕ => ((q ^ (6*n+4)) / ((1 : ℂ) - (q ^ (6*n+4))))) ∧
    ((∑' n : ℕ, (((((-1 : ℂ) ^ (n)) * (qPoch q (q ^ (2)) (n))) / (qPoch (-q) q (2*n))) * (q ^ (n^2)))) + ((2 : ℂ) * (∑' n : ℕ, (((qPoch (-q) q (2*n+1)) / (qPoch q (q ^ (2)) (n+1))) * (q ^ (n+1)))))) =
      (((qPochInf (-q) (q ^ (2))) / (thetaPhi (-(q ^ (2))))) * (((1 : ℂ) + ((6 : ℂ) * (∑' n : ℕ, ((q ^ (6*n+2)) / ((1 : ℂ) - (q ^ (6*n+2))))))) - ((6 : ℂ) * (∑' n : ℕ, ((q ^ (6*n+4)) / ((1 : ℂ) - (q ^ (6*n+4)))))))) := by sorry
end RamanujanLostNotebook.PartII
