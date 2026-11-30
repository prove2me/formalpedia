-- Prove2me | Theorems.hex_48.hex_66.Thm_MLAMaxDelay_RandomizedTimer_rc_timer_causal
-- name    : MLAMaxDelay.RandomizedTimer.rc_timer_causal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:44:20.486343+00:00
-- url     : https://prove2.me/theorems/486684a2-f904-51ad-a295-8dd58a3dd50a
-- title:
--   OPT-Timer($\theta$) is causal
-- statement:
--   Fix a weighted rooted tree $T$ and a parameter $\theta\in[0,1]$. OPT-Timer($\theta$) (Algorithm 2, with zero-cost requests served immediately on arrival) is an online algorithm: for any two inputs $I,J$ and any time $t$, if the labelled arrivals revealed by time $t$ coincide (same labels, arrival times and locations among the requests with arrival time $\le t$), then the services performed by time $t$ (services with time $\le t$, in schedule order) coincide as well.
--
--   This is the causality requirement of Section 2: decisions at time $t$ use only the revealed history.
-- source:
--   Lu, Ren, Liu, Tang, Online Multi-Level Aggregation with Maximum Delay, STOC 2027 submission #217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/217.pdf, Section 2, p. 4 (online decisions) and Algorithm 2, p. 8

import Definitions.hex_b1.hex_25.Def_MLAMaxDelay_RandomizedTimer_Timer

namespace MLAMaxDelay.RandomizedTimer

theorem rc_timer_causal {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (θ : ℝ)
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Causal (fun I => optTimer T I θ) := by sorry

end MLAMaxDelay.RandomizedTimer
