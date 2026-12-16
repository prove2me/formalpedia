-- Prove2me | Theorems.hex_46.hex_57.Thm_RamanujanLostNotebook_PartII_entry_3_6_3
-- name    : RamanujanLostNotebook.PartII.entry_3_6_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T08:32:56.650736+00:00
-- url     : https://prove2.me/theorems/4657fa0f-71d1-47dc-abc4-7009fbecc0e0
-- title:
--   Coherent fourth-root bilateral convolution
-- statement:
--   For complex q,a,b with |q|<1 and ab≠0, set r=exp(Log(q)/4) when q≠0 and r=0 when q=0. Require (bq;q)_n≠0 and (br²;q)_n≠0 for every n≥0, all the displayed series converge absolutely and
--   $(\sum_{z\in\mathbb Z}({a}^{z}\,{r}^{z^2})\,\sum_{m\ge0}\frac{((({-1}^{m}\,{a}^{m})\,{b}^{m})\,{r}^{m^2})}{(q;q)_{m}})=((((b\,q);q)_{\infty}\,((\frac{r}{a}\,\sum_{n\ge0}\frac{{q}^{n^2+n}}{({a}^{2*n}\,((b\,q);q)_{n})})+(\frac{r}{a}\,\sum_{n\ge0}(((({-1}^{n+1}\,{a}^{2*(n+1)})\,{b}^{n+1})\,{q}^{n*(n+1)/2})\,(\frac{1}{b};q)_{n+1}))))+(((b\,{r}^{2});q)_{\infty}\,(\sum_{n\ge0}\frac{{q}^{(n+1)^2}}{({a}^{2*(n+1)}\,((b\,{r}^{2});q)_{n+1})}+\sum_{n\ge0}(((({-1}^{n}\,{a}^{2*n})\,{b}^{n})\,{r}^{2*n^2})\,(\frac{{r}^{2}}{b};q)_{n}))))$. Here (x;Q)_n=∏_{j=0}^{n−1}(1−xQ^j), (x;Q)_∞=∏_{j≥0}(1−xQ^j), f(x,y)=∑_{z∈ℤ}x^{z(z+1)/2}y^{z(z−1)/2}, φ(q)=∑_{z∈ℤ}q^{z²}, and ψ(q)=∑_{n≥0}q^{n(n+1)/2}; only the objects appearing in the formula are used. Differs from the printed source: we specify the coherent branch r=exp(Log(q)/4) for q≠0, r=0 at q=0, and use r² for q^(1/2); b≠0 and the two finite-denominator exclusions are explicit. These are our branch interpretation and regular-locus restrictions. At b=2,q=1/2, (bq;q)₁=0. The q=0 endpoint is retained. The independent pre-compile audit confirms the coherent-root interpretation and regular locus: maximum residual 7.483181e-43 and minimum agreement 42.210 digits under coherent roots. These finite-cutoff numerical comparisons are evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we specify the coherent branch r=exp(Log(q)/4) for q≠0, r=0 at q=0, and use r² for q^(1/2); b≠0 and the two finite-denominator exclusions are explicit. These are our branch interpretation and regular-locus restrictions. At b=2,q=1/2, (bq;q)₁=0. The q=0 endpoint is retained. The independent pre-compile audit confirms the coherent-root interpretation and regular locus: maximum residual 7.483181e-43 and minimum agreement 42.210 digits under coherent roots. These finite-cutoff numerical comparisons are evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 3, Entry 3.6.3, p. 76, eq. (3.6.3).

import Mathlib
import Definitions.hex_29.hex_cd.Def_RamanujanLostNotebook_PartII_ch03_ch03FourthRoot
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf

namespace RamanujanLostNotebook.PartII
theorem entry_3_6_3 (q a b : ℂ) (hq : ‖q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hfin : ∀ n : ℕ, qPoch (b * q) q n ≠ 0 ∧ qPoch (b * (ch03FourthRoot q) ^ 2) q n ≠ 0) :
    Summable (fun z : ℤ => ((a ^ (z)) * ((ch03FourthRoot q) ^ (z^2)))) ∧
    Summable (fun m : ℕ => ((((((-1 : ℂ) ^ (m)) * (a ^ (m))) * (b ^ (m))) * ((ch03FourthRoot q) ^ (m^2))) / (qPoch q q (m)))) ∧
    Summable (fun n : ℕ => ((q ^ (n^2+n)) / ((a ^ (2*n)) * (qPoch (b * q) q (n))))) ∧
    Summable (fun n : ℕ => ((((((-1 : ℂ) ^ (n+1)) * (a ^ (2*(n+1)))) * (b ^ (n+1))) * (q ^ (n*(n+1)/2))) * (qPoch ((1 : ℂ) / b) q (n+1)))) ∧
    Summable (fun n : ℕ => ((q ^ ((n+1)^2)) / ((a ^ (2*(n+1))) * (qPoch (b * ((ch03FourthRoot q) ^ (2))) q (n+1))))) ∧
    Summable (fun n : ℕ => ((((((-1 : ℂ) ^ (n)) * (a ^ (2*n))) * (b ^ (n))) * ((ch03FourthRoot q) ^ (2*n^2))) * (qPoch (((ch03FourthRoot q) ^ (2)) / b) q (n)))) ∧
    ((∑' z : ℤ, ((a ^ (z)) * ((ch03FourthRoot q) ^ (z^2)))) * (∑' m : ℕ, ((((((-1 : ℂ) ^ (m)) * (a ^ (m))) * (b ^ (m))) * ((ch03FourthRoot q) ^ (m^2))) / (qPoch q q (m))))) =
      (((qPochInf (b * q) q) * ((((ch03FourthRoot q) / a) * (∑' n : ℕ, ((q ^ (n^2+n)) / ((a ^ (2*n)) * (qPoch (b * q) q (n)))))) + (((ch03FourthRoot q) / a) * (∑' n : ℕ, ((((((-1 : ℂ) ^ (n+1)) * (a ^ (2*(n+1)))) * (b ^ (n+1))) * (q ^ (n*(n+1)/2))) * (qPoch ((1 : ℂ) / b) q (n+1))))))) + ((qPochInf (b * ((ch03FourthRoot q) ^ (2))) q) * ((∑' n : ℕ, ((q ^ ((n+1)^2)) / ((a ^ (2*(n+1))) * (qPoch (b * ((ch03FourthRoot q) ^ (2))) q (n+1))))) + (∑' n : ℕ, ((((((-1 : ℂ) ^ (n)) * (a ^ (2*n))) * (b ^ (n))) * ((ch03FourthRoot q) ^ (2*n^2))) * (qPoch (((ch03FourthRoot q) ^ (2)) / b) q (n))))))) := by sorry
end RamanujanLostNotebook.PartII
