-- Prove2me | Theorems.hex_24.hex_e0.Thm_NSWUGHard_Red_small_bound
-- name    : NSWUGHard.Red.small_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:03:01.466677+00:00
-- url     : https://prove2.me/theorems/24e018b0-3208-5d78-8663-74d657fda308
-- title:
--   Utility of small goods in the NO case of Theorem 4.1
-- statement:
--   Let $L$ be bi-regular with an edge, $0<\varepsilon<1$, and $X$ any allocation of the reduction instance; let $f_a(x)=1$ iff $(a,x)$ receives a large good of $a$, and $f_b(x)=\mathbb E_{a\in\mathrm{Nbd}(b)}f_a(x\circ\pi_{a,b})$. Then the small goods held by agents without a large good of their own group are worth in total at most
--   $$1-\frac1{|B|}\sum_{b\in B}\mathbb E_{(x^1,\dots,x^4)\sim p_\varepsilon}\Big[\prod_{j=1}^4 f_b(x^j)\Big].$$
--
--   This is the computation leading to (7) in the NO case of Theorem 4.1.
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), proof of Theorem 4.1, NO Case, p. 18

import Mathlib
import Definitions.hex_ae.hex_83.Def_NSWUGHard_Reduction
import Definitions.hex_30.hex_1a.Def_NSWUGHard_GoodNodes

noncomputable section
open Classical

namespace NSWUGHard.Red

/-- The small goods held by agents without an own large good are worth at most
`1 − E_b E_{p_ε}[Π_j f_b(x^j)]` (proof of Theorem 4.1, NO case, up to (7)). -/
theorem small_bound (L : UGInstance) (hreg : L.IsBiregular) (hE : L.E.Nonempty) (ε δ : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (X : Allocation L.RAgent (L.RGood δ)) :
    ∑ u ∈ Finset.univ.filter (fun u : L.RAgent => ¬ L.OwnLargeRecipient X u),
        ∑ s : L.SmallGood, (if X (Sum.inl s) = some u then L.redVal ε δ 0 u (Sum.inl s) else 0) ≤
      1 - (∑ b : Fin L.nB, ∑ x : Fin 4 → Fin L.R → Fin 3,
            pEps L.R ε x * ∏ j : Fin 4, L.fB (L.fA X) b (x j)) / (L.nB : ℝ) := by sorry

end NSWUGHard.Red
