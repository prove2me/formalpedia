-- Prove2me | Theorems.hex_13.hex_f1.Thm_ChoresWMMS_exists_4125_wmms
-- name    : ChoresWMMS.exists_4125_wmms
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:51:15.115161+00:00
-- url     : https://prove2.me/theorems/13f1a453-0ee7-585c-b824-a3a28f3a6718
-- title:
--   Every instance admits a $4.125$-WMMS allocation
-- statement:
--   Every chore instance with positive weights and nonnegative additive costs admits a $4.125$-WMMS allocation: there is an allocation $A$ with
--   $$
--   v_i(A_i)\le 4.125\cdot\mathrm{WMMS}_i\qquad\text{for every agent } i .
--   $$
--
--   This strengthens Theorem 1 with Theorem 3 of the mission paper, which give a $12$-WMMS allocation, and its formalized goal `exists_twelve_wmms`. It follows from the universal bound $\alpha(\rho,r)$ of Nguyen, Elbassioni and Rothe (Theorem 4.2) at the rational parameters $\rho=\tfrac{11}{10}$ and $r=3$, where
--   $$
--   \alpha\bigl(\tfrac{11}{10},3\bigr)=\tfrac{11}{10}+\frac{1+\ln\frac{30}{11}}{\frac{10}{11}(1+\ln\frac{11}{10})-\frac13}\approx4.1243<4.125 .
--   $$
--   The paper's optimal constant is $\alpha^\star=4.12423\ldots$, and the best possible universal factor is at least $e$.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Theorem 4.2 and Lemma 4.1 (alpha* = 4.12423...), pp. 4, 10; strengthens Theorems 1 and 3 of Li, Wang, Xing, arXiv:2510.06581v2 (12-WMMS).

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

theorem exists_4125_wmms {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] (I : ChoresWMMS.Instance N M) (hI : I.Valid) :
    ∃ A : M → N, IsApproxWMMS I 4.125 A := by sorry

end ChoresWMMS
