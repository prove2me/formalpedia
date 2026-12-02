-- Prove2me | Theorems.hex_04.hex_4d.Thm_QueueBandit_QUCB_lemma_11L_hoeffding
-- name    : QueueBandit.QUCB.lemma_11L_hoeffding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:31:16.494406+00:00
-- url     : https://prove2.me/theorems/044d876e-d320-5696-a295-144c64761705
-- title:
--   Lemma 11, events (7)–(8): Hoeffding bound for adaptively sampled links
-- statement:
--   This is the concentration step behind events (7) and (8) in the proof of Lemma 11 of the source, stated for the adaptively sampled link statistics of Q-UCB.
--
--   Let $(\lambda,\mu)$ be an instance of the $U\times K$ switch, let $\mathbb P$ be the law of the system (initial queues and i.i.d. per-slot seeds), and run Q-UCB with any covering family and any tie-breaking rules. For a link $(u,k)$ and $n\ge 0$, let $N_{uk}(n)$ be the number of slots among $1,\dots,n$ in which server $k$ was assigned to queue $u$, and let $S_{uk}(n)$ be the total service observed on that link in those slots (so $\hat\mu_{uk}=S_{uk}(n)/N_{uk}(n)$). Then for every integer $s\ge 1$ and every $x\ge 0$,
--
--   $$\mathbb P\big[N_{uk}(n)=s,\ S_{uk}(n)-\mu_{uk}s\ge x\big]\le e^{-2x^2/s},\qquad \mathbb P\big[N_{uk}(n)=s,\ S_{uk}(n)-\mu_{uk}s\le -x\big]\le e^{-2x^2/s}.$$
--
--   The source proves (7) and (8) by coupling the $l$-th service observed on a link with a fixed i.i.d. sequence $X_{uk}(l)$ and applying Hoeffding's inequality to its partial sums. The statement above is the same tail bound for the number of samples actually taken by the algorithm: the bound holds although $N_{uk}(n)$ is random and depends on past observations. Union bounds over $n$ and $s$ then give (7) and (8).
--
--   **Formalization Note** `(A.hist I n ω).count u k` is $N_{uk}(n)$ and `(A.hist I n ω).served u k` is $S_{uk}(n)$; the two bounds are returned as a conjunction.
-- source:
--   Krishnasamy, Sen, Johari and Shakkottai, arXiv:1604.06377v4, pp. 25–27, proof of Lemma 11, events (7) and (8) and bounds (11)–(12); adaptive-sampling form of the Hoeffding step

import Mathlib
import Definitions.hex_6f.hex_12.Def_QueueBandit_QUCB_Model
import Definitions.hex_81.hex_e5.Def_QueueBandit_QUCB_Algorithm1

namespace QueueBandit.QUCB

theorem lemma_11L_hoeffding {U K : ℕ} (I : Instance U K) (A : QUCBRule U K) (u : Fin U)
    (k : Fin K) (n s : ℕ) (hs : 0 < s) (x : ℝ) (hx : 0 ≤ x) :
    I.P.real {ω | (A.hist I n ω).count u k = s ∧
        x ≤ ((A.hist I n ω).served u k : ℝ) - I.mu u k * s} ≤ Real.exp (-(2 * x ^ 2 / s)) ∧
    I.P.real {ω | (A.hist I n ω).count u k = s ∧
        ((A.hist I n ω).served u k : ℝ) - I.mu u k * s ≤ -x} ≤ Real.exp (-(2 * x ^ 2 / s)) := by
  sorry

end QueueBandit.QUCB
