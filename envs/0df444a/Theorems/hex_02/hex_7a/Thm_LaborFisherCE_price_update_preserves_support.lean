-- Prove2me | Theorems.hex_02.hex_7a.Thm_LaborFisherCE_price_update_preserves_support
-- name    : LaborFisherCE.price_update_preserves_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:14:13.166847+00:00
-- url     : https://prove2.me/theorems/027aa28a-20c4-554f-a618-344c77a6ec3c
-- title:
--   A price update preserves the optimality of every positive flow
-- statement:
--   In a linear labor market satisfying the standing assumptions and Assumption 1, suppose prices are positive and every positive payment uses an optimal edge. Let $S$ be the tasks whose prices will increase, and assume neither a spending nor an earning transfer across its boundary is available. Increase prices on $S$ by a common factor $a>1$, with no new optimal edge at any factor strictly between $1$ and $a$. At the resulting prices,
--   $$
--    b_{i\ell}>0\implies \ell\in\mathrm{MBB}_i,\qquad e_{j\ell}>0\implies \ell\in\mathrm{MPB}_j.
--   $$
--   This preserves the allocation invariant at the price update of Algorithm 1.
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, https://arxiv.org/pdf/2606.15060v1, Section 4, Lemma 2, p. 13, proof in Appendix D.1.

import Definitions.hex_e7.hex_1d.Def_LaborFisherCE_Algorithm1
open LaborFisherCE Finset

theorem LaborFisherCE.price_update_preserves_support {n m k} (M : LinearMarket n m k) (hM : M.Standing) (hA : M.Assumption1)
    (s : AlgState n m k) (hp : ∀ l, 0 < s.p l)
    (hb : ∀ i l, 0 < s.b i l → IsMBB M.v s.p i l)
    (he : ∀ j l, 0 < s.e j l → IsMPB M.c s.p l j)
    (hbs : ¬ ∃ i l r, SpendMoveAvail M s i l r)
    (hes : ¬ ∃ j l r, EarnMoveAvail M s j l r)
    (a : ℝ) (ha : 1<a)
    (hmin : ∀ t, 1<t → t<a → ¬ NewEdge M s.p (scaleOn s.S t s.p)) :
    (∀ i l, 0 < s.b i l → IsMBB M.v (scaleOn s.S a s.p) i l) ∧
    (∀ j l, 0 < s.e j l → IsMPB M.c (scaleOn s.S a s.p) l j) := by sorry
