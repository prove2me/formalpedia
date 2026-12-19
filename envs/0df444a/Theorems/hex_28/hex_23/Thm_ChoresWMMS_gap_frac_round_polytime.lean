-- Prove2me | Theorems.hex_28.hex_23.Thm_ChoresWMMS_gap_frac_round_polytime
-- name    : ChoresWMMS.gap_frac_round_polytime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:18:10.651271+00:00
-- url     : https://prove2.me/theorems/2823db6c-24aa-52ca-b804-5c3d5d810069
-- title:
--   Polytime Shmoys–Tardos rounding: fractional $x$ with thresholds $T$ $\Rightarrow$ $v_i(A_i)\le2T_i$
-- statement:
--   Polynomial-time Shmoys–Tardos rounding of a fractional assignment (Appendix A.2, citing [29]), in the encoding of `ChoresWMMS_Complexity`.
--
--   There is a function $R_d$ on bit strings, polynomial-time computable on Cook's one-tape Turing machine, with the following property. Let $I$ be a valid rational instance (positive weights, nonnegative costs) with agents $1,\dots,n$ and items $e_1,\dots,e_m$. Let $T_1,\dots,T_n$ be rational thresholds, and let $x\in\mathbb Q^{n\times m}$ satisfy
--   $$
--   x_{ij}\ge0,\qquad \sum_{i}x_{ij}=1,\qquad x_{ij}>0\Rightarrow v_i(e_j)\le T_i,\qquad \sum_j v_i(e_j)x_{ij}\le T_i .
--   $$
--   Then on input $\langle I\rangle\langle T_1\rangle\cdots\langle T_n\rangle\langle x_{11}\rangle\cdots\langle x_{nm}\rangle$, $R_d$ outputs the code of an allocation $A$ with
--   $$
--   v_i(A_i)\le 2T_i\qquad(i=1,\dots,n).
--   $$
--
--   This is the rounding theorem of Shmoys and Tardos for the generalized assignment problem. One splits each agent into $\lceil\sum_j x_{ij}\rceil$ slots, fills the slots with items in decreasing cost order, and takes an integral matching in the resulting bipartite graph. Each agent then gets load at most $\sum_j v_i(e_j)x_{ij}$ plus one item of cost at most $T_i$. The purely mathematical rounding statement is proved on the platform as `ChoresWMMS.lp_round_two`; this statement asks for a polynomial-time machine.
--
--   **Formalization Note** Polynomial time is `CookPvsNP.PolyTimeComputable` on `List Bool`; the output is `allocationCode A`.
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (pp. 29-30): we can apply standard rounding techniques [29] to find a 2alpha-WMMS allocation in polynomial time; [29] Shmoys & Tardos, An approximation algorithm for the generalized assignment problem, Math. Program. 62:461-474, 1993.

import Definitions.hex_21.hex_44.Def_ChoresWMMS_Complexity

namespace ChoresWMMS

open RatInstance

theorem gap_frac_round_polytime :
    ∃ Rd : List Bool → List Bool, CookPvsNP.PolyTimeComputable Rd ∧
      ∀ (I : RatInstance) (T : Fin (I.nPred + 1) → ℚ) (x : Fin (I.nPred + 1) → Fin I.m → ℚ),
        I.toInstance.Valid →
        (∀ i j, 0 ≤ x i j) → (∀ j, ∑ i, x i j = 1) →
        (∀ i j, 0 < x i j → I.v i j ≤ T i) → (∀ i, ∑ j, I.v i j * x i j ≤ T i) →
        ∃ A : Fin I.m → Fin (I.nPred + 1),
          Rd (I.code ++ (List.finRange (I.nPred + 1)).flatMap (fun i => encRat (T i)) ++
              (List.finRange (I.nPred + 1)).flatMap
                (fun i => (List.finRange I.m).flatMap (fun j => encRat (x i j)))) =
            allocationCode A ∧
          ∀ i, I.toInstance.cost i (bundle A i) ≤ 2 * T i := by sorry

end ChoresWMMS
