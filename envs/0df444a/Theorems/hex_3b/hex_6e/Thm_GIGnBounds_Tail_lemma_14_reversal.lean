-- Prove2me | Theorems.hex_3b.hex_6e.Thm_GIGnBounds_Tail_lemma_14_reversal
-- name    : GIGnBounds.Tail.lemma_14_reversal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:19:04.726716+00:00
-- url     : https://prove2.me/theorems/3b6ee81b-38d4-5c9b-bfb9-8729cc497f22
-- title:
--   Lemma 14, step 2: time reversal of equilibrium renewal processes
-- statement:
--   **Second half of Lemma 14: time reversal of the stationary input.**
--
--   Let $m\ge1$. Let $A_e$ be an equilibrium renewal counting process whose inter-renewal times are distributed as $A$, and let $N_{e,1},\dots,N_{e,m}$ be equilibrium renewal counting processes whose inter-renewal times are distributed as $S$. All $m+1$ processes are independent. Assume $0<\mathbb E[A],\mathbb E[S]<\infty$. In an equilibrium renewal process the first renewal epoch is drawn from the equilibrium law $R(\cdot)$, and the later inter-renewal times are i.i.d. with the given law. Let $Q^{m}_{\mathrm{res}}(t)$ be the number in system at time $t$ in the FCFS GI/GI/$m$ queue $\mathcal Q^{m}_{\mathrm{res}}$. Its first arrival is distributed as $R(A)$, and all $m$ servers are busy at time $0$ with i.i.d. residual service times distributed as $R(S)$, independent of the arrivals.
--
--   Then for all $t,x>0$,
--
--   $$
--   \mathbb P\Big(\sup_{0\le s\le t}\Big[\big(A_e(t)-A_e(s)\big)-\sum_{i=1}^m\big(N_{e,i}(t)-N_{e,i}(s)\big)\Big]\ge x\Big)\;\le\;\mathbb P\Big(\sup_{0\le s\le t}\Big[A_e(s)-\sum_{i=1}^m N_{e,i}(s)\Big]\ge x\Big).
--   $$
--
--   An equilibrium renewal process is stationary and its law is invariant under time reversal. So the increments over the trailing windows $(s,t]$ behave jointly like the increments over the leading windows $[0,t-s)$. This turns the backward supremum from `GIGnBounds.Tail.lemma_14_coupling` into the forward supremum in Lemma 14.
--
--   **Formalization Note** The processes come from a `RenewalFamily` on an arbitrary probability space. Both suprema are `EReal` suprema over $s\in[0,t]$ (`supUpTo`). The hypothesis $x>0$ makes the boundary term $s=t$ (which equals $0$) irrelevant.
-- source:
--   Li–Goldberg, Simple and explicit bounds for multi-server queues with 1/(1−ρ) scaling, arXiv:1706.04628v3, p. 36, Lemma 14, which is quoted from Gamarnik–Goldberg, Steady-state GI/GI/n queue in the Halfin–Whitt regime, Ann. Appl. Probab. 23(6) (2013) 2382–2419, arXiv:1103.1709 (comparison with the modified system in which servers are kept busy, followed by time reversal of the stationary renewal input)

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting

open MeasureTheory ProbabilityTheory

namespace GIGnBounds.Tail

theorem lemma_14_reversal (m : ℕ) (hm : 0 < m) (μA μS : Measure ℝ) [IsProbabilityMeasure μA] [IsProbabilityMeasure μS]
    (hA : IsTimeLaw μA) (hS : IsTimeLaw μS)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : RenewalFamily Ω P m μA μS) (t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    P.real {ω | (x : EReal) ≤ supUpTo (fun s => ((F.Ae ω t : ℝ) - F.Ae ω s) - ∑ i, ((F.Ne i ω t : ℝ) - F.Ne i ω s)) t} ≤
      P.real {ω | (x : EReal) ≤ supUpTo (fun s => (F.Ae ω s : ℝ) - ∑ i, (F.Ne i ω s : ℝ)) t} := by sorry

end GIGnBounds.Tail
