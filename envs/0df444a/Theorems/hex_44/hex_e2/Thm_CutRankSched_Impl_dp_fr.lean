-- Prove2me | Theorems.hex_44.hex_e2.Thm_CutRankSched_Impl_dp_fr
-- name    : CutRankSched.Impl.dp_fr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:06:16.016464+00:00
-- url     : https://prove2.me/theorems/44e28c63-84d1-5542-b3e9-c1f5e9346929
-- title:
--   The cut-rank DP (Algorithm 1) as a stack program within $K(|E|+1)^K 2^{K\kappa_\pi} S_b(I,L)$ steps
-- statement:
--   **The cut-rank DP as a stack program.** There are a fixed program $P$ of the four-stack Groundwork machine model and a constant $K$ such that, for every valid instance $I$ (with $n$ events, cut-rank $\kappa_\pi$ and residual frontier width $w^\circ$) and every budget $L\ge 1$, the following holds. Started on the main stack holding $\mathrm{compact}(E,w)$, with $E$ the encoding of $I$ and $w$ the binary encoding of $L$, the program halts within $T$ steps with the main stack holding a word $r$ and all other stacks empty, where:
--
--   1. the first bit of $r$ is $1$ if and only if $I$ is feasible with $L$ layers;
--   2. if $I$ is feasible, the rest of $r$ is the encoding of a feasible layer assignment $\lambda:[n]\to[L]$;
--   3. $|r| \le K(|E|+1)^K$;
--   4. the running time satisfies
--   $$T \;\le\; K\,(|E|+1)^K\, 2^{K\kappa_\pi}\, S_b(I,L), \qquad S_b(I,L)=2^{\kappa_\pi(\kappa_\pi+1)/2}(L+1)^{\kappa_\pi}L^{w^\circ}.$$
--
--   This is Algorithm 1 run on a stack machine: the trivial cases ($n=0$, $L\ge n$, $mL<n$), the layer-by-layer DP over states (flag of subspaces, frontier labels) with duplicate removal, and the recovery of an assignment from the stored layers. It is the algorithmic content of Theorem 5.2; together with the machine wrapper it gives the stated time and space bounds.
--
--   **Formalization Note** `compact` and `Sb` are the platform definitions in `CutRankSched_Impl_Base`; `Fr` is the Groundwork fragment type and `Within` its bounded-time run relation.
-- source:
--   Zhao–Chen–Li–Kong–Peng–Yu–Yue, Cut-Rank Dynamic Programming for Fixed-Event Hardware-Constrained Pauli-Rotation Scheduling, STOC 2027 submission, Theorem 5.2 (p.10) and its proof (machine realization of Algorithm 1)

import Definitions.hex_a3.hex_df.Def_CutRankSched_Impl_Base
import Definitions.hex_f7.hex_58.Def_ToTuring_TM_Stacks
import Definitions.hex_16.hex_26.Def_ToTuring_Enc
import Definitions.hex_09.hex_06.Def_CutRankSched_Feasible
import Definitions.hex_a2.hex_4c.Def_CutRankSched_IsSchedule
import Definitions.hex_16.hex_a8.Def_CutRankSched_encSchedule
import Definitions.hex_23.hex_15.Def_CutRankSched_encInstance
import Definitions.hex_e7.hex_ef.Def_CutRankSched_Instance_Valid

set_option autoImplicit false

open CutRankSched Groundwork Groundwork.TM OAI.Algorithms.SubexponentialSAT

namespace CutRankSched.Impl

theorem dp_fr : ∃ (P : Fr) (K : ℕ), ∀ (I : Instance) (L : ℕ), I.Valid → 1 ≤ L →
    ∃ (res : List Bool) (T : ℕ),
      P.Within (st (wd (compact (encInstance I) (SqrtLogSpace.countWord L))) [] [] []) T
        (st (wd res) [] [] []) ∧
      (res.head?.getD false = true ↔ Feasible I L) ∧
      (Feasible I L → ∃ lam : Fin I.n → Fin L, IsSchedule I L lam ∧ res.tail = encSchedule lam) ∧
      res.length ≤ K * ((encInstance I).length + 1) ^ K ∧
      T ≤ K * ((encInstance I).length + 1) ^ K * 2 ^ (K * cutRank I) * Sb I L := by sorry

end CutRankSched.Impl
