-- Prove2me | Theorems.hex_33.hex_f5.Thm_CutRankSched_Impl_top_machine
-- name    : CutRankSched.Impl.top_machine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:06:14.93087+00:00
-- url     : https://prove2.me/theorems/33f5d37a-5c37-5491-b812-aa412200d451
-- title:
--   Machine wrapper: a stack program on the compacted input yields a PrimitiveMachine with input-once space
-- statement:
--   **Machine wrapper for the cut-rank DP.** Let $P$ be a fixed program of the four-stack Groundwork machine model. Suppose that, for bit strings $E$, $w$ and $r$, the program $P$ transforms the main stack holding the word $\mathrm{compact}(E,w)$ into the main stack holding $r$ within $T$ steps, with all other stacks empty before and after.
--
--   Then there are one `PrimitiveMachine` $M$, one output tape and one constant $c$, independent of $E$, $w$, $r$ and $T$, such that $M$ on the input $\mathrm{enc}(E,w)$ (the list encoding of the pair $[E,w]$):
--
--   1. halts in the accepting/rejecting state given by the first bit of $r$;
--   2. leaves the remaining bits $r_2 r_3\cdots$ on the output tape;
--   3. runs in time at most
--   $$c\,\bigl(|\mathrm{enc}(E,w)| + T + |r| + 1\bigr);$$
--   4. at every moment has visited at most
--   $$|\mathrm{enc}(E,w)| + c\,\bigl(|E| + T + |r| + 1\bigr)$$
--   tape cells.
--
--   The point of item 4 is that the binary budget $w$ is read only once from the input tape and never copied beyond its first $|E|$ bits, so the work space is independent of $\log L$. This is the generic part of the machine realization of Algorithm 1 in the proof of Theorem 5.2: the DP itself is supplied as the program $P$.
--
--   **Formalization Note** The model is the published `SubexponentialSAT` `PrimitiveMachine` with `locatedStep` and `visitedSpace`. The input tape is counted in the visited space, which is why $|\mathrm{enc}(E,w)|$ appears once in item 4.
-- source:
--   Zhao–Chen–Li–Kong–Peng–Yu–Yue, Cut-Rank Dynamic Programming for Fixed-Event Hardware-Constrained Pauli-Rotation Scheduling, STOC 2027 submission, Theorem 5.2 (p.10) and its proof (machine realization of Algorithm 1)

import Definitions.hex_a3.hex_df.Def_CutRankSched_Impl_Base
import Definitions.hex_89.hex_49.Def_DetDLP_PolyTBridge

set_option autoImplicit false

open Groundwork Groundwork.TM
open OAI.Algorithms.SubexponentialSAT OAI.Algorithms.SubexponentialSAT.Computation
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace

namespace CutRankSched.Impl

theorem top_machine (P : Fr) :
    ∃ (M : PrimitiveMachine) (out : Fin M.tapeCount) (c : ℕ),
      ∀ (E Lw res : List Bool) (T : ℕ),
        P.Within (st (wd (compact E Lw)) [] [] []) T (st (wd res) [] [] []) →
        ∃ (time : ℕ) (final : LocatedCfg M),
          Trace (locatedStep M) time (locatedInit M (Encoding.encodeList id [E, Lw])) final ∧
          final.config.state = Sum.inl (res.head?.getD false) ∧
          final.config.tapes out = Turing.Tape.mk₁ (res.tail.map some) ∧
          time ≤ c * ((Encoding.encodeList id [E, Lw]).length + T + res.length + 1) ∧
          ∀ (k : ℕ) (c' : LocatedCfg M), k ≤ time →
            Trace (locatedStep M) k (locatedInit M (Encoding.encodeList id [E, Lw])) c' →
            visitedSpace c' ≤ (Encoding.encodeList id [E, Lw]).length +
              c * (E.length + T + res.length + 1) := by sorry

end CutRankSched.Impl
