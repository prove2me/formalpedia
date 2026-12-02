-- Prove2me | Theorems.hex_1b.hex_48.Thm_QueueBandit_QUCB_lemma_11L
-- name    : QueueBandit.QUCB.lemma_11L
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:47:27.425186+00:00
-- url     : https://prove2.me/theorems/1b486ff7-1d04-5ab1-a457-1de717aa9365
-- title:
--   Lemma 11 (late window): Q-UCB exploits only optimal links after $(K-1)w(t)$
-- statement:
--   This is Lemma 11 of the source with the window of the event $\mathcal E_1$ moved to the late part $\big((K-1)w(t),\,t\big]$, under the hypotheses of Theorem 5.
--
--   Let $(\lambda,\mu)$ be an instance of the $U\times K$ switch satisfying Assumptions 1 and 2, with $2\le K$ and $U\le K$, and let $\mathbb P$ be the law of the system. Run Q-UCB with any covering explore family and any tie-breaking rules. Fix $\beta>1$, put $w(t)=t^{1-1/\beta}$, and let $\Delta=\min_{u,\,k\ne k^*_u}(\mu^*_u-\mu_{uk})$. Let
--   $$\mathcal E_1'=\Big\{\sum_{l=\lfloor (K-1)w(t)\rfloor+1}^{t}\ \sum_{u}\sum_{k\ne k^*_u} I_{uk}(l)=0\Big\}$$
--   be the event that Q-UCB never exploits a sub-optimal link in the late window (definition `QueueBandit_QUCB_E1late`). Assume, for some queue $u$, the hypotheses of Theorem 5:
--   1. $t\ge 5800$ and $t\ge \exp\!\big(4/(\Delta^2(1-1/\beta)^3)\big)$;
--   2. $w(t)/\log t\ge 2/\epsilon_u$;
--   3. $v_u(t)+v'_u(t)\le t/2$.
--
--   Then
--   $$\mathbb P\big[(\mathcal E_1')^{c}\big]\ \le\ \frac{UK}{6t^3}.$$
--
--   This is the form of Lemma 11 used in the proof of Theorem 5, together with the late-window Lemmas 13–17 (`lemma_13L`, …, `lemma_17L`). The source states the bound for the window $(w(t),t]$. With that window the sampling event (6) can fail when $K$ is large: the explore probability is capped at $1$, so a link may be sampled only on the order of $\log^2 t$ times by time $w(t)$, and then the UCB bonus exceeds the gap $\Delta$. Starting the window at $(K-1)w(t)$ restores enough samples on every link, and the source's argument (events (6)–(8)) goes through. Hypothesis 3 forces $\log t\ge 10.5$, which supplies the numerical slack.
-- source:
--   Krishnasamy, Sen, Johari and Shakkottai, arXiv:1604.06377v4, pp. 25–27, Lemma 11 and its proof (events (6)–(8), bounds (9)–(13)); late-window variant with E_1 replaced by E_1' (window ((K-1)w(t), t]) under the hypotheses of Theorem 5 (p. 24)

import Mathlib
import Definitions.hex_6f.hex_12.Def_QueueBandit_QUCB_Model
import Definitions.hex_81.hex_e5.Def_QueueBandit_QUCB_Algorithm1
import Definitions.hex_4a.hex_25.Def_QueueBandit_QUCB_E1late

namespace QueueBandit.QUCB

theorem lemma_11L {U K : ℕ} (hUK : U ≤ K) (hK : 2 ≤ K) (I : Instance U K)
    (A : QUCBRule U K) (β : ℝ) (hβ : 1 < β) (u : Fin U) (t : ℕ) (ht : 5800 ≤ t)
    (hΔ : Real.exp (4 / (I.gap ^ 2 * (1 - 1 / β) ^ 3)) ≤ t)
    (hw : 2 / I.eps u ≤ w β t / Real.log t) (hv : I.v β u t + I.vPrime β u t ≤ (t : ℝ) / 2) :
    I.P.real (A.E1late I β t)ᶜ ≤ (U : ℝ) * K / (6 * (t : ℝ) ^ 3) := by sorry

end QueueBandit.QUCB
