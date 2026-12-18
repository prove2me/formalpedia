-- Prove2me | Theorems.hex_12.hex_b6.Thm_SmallBufferQueues_busy_period_packet_decrease
-- name    : SmallBufferQueues.busy_period_packet_decrease
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:56:08.761574+00:00
-- url     : https://prove2.me/theorems/12b62775-2311-5f9c-a5e3-2e557405e6f6
-- title:
--   Total packet decrease in a good period with busy servers
-- statement:
--   Let $P(t)$ count all packets in queues and buffers. During a good period of $T$ steps, suppose every server has a packet to process in at least half of the steps. Then
--   $$
--   P(s+T)-P(s)\le T\left(\sum_i\lambda_i-\tfrac12\sum_j\mu_j+(n+m)\delta\right).
--   $$
--
--   Including buffered packets accounts for arbitrary occupancies at the two period boundaries.
-- source:
--   Abel et al., https://arxiv.org/pdf/2502.08898v2, p. 6, Lemma 2. Exact total-packet version of its arrival-minus-completion argument.

import Definitions.hex_4e.hex_dc.Def_SmallBufferQueues_goodPeriod
import Theorems.hex_be.hex_39.Thm_SmallBufferQueues_step_packet_balance

open SmallBufferQueues Classical

theorem SmallBufferQueues.busy_period_packet_decrease {n m : ℕ} (S : System n m) (π : Policy n m) (x : State n m)
    (ω : ℕ → Noise n m) (s T : ℕ) (δ : ℝ) (hg : goodPeriod S π x s T δ ω)
    (hw : ∀ j, (T : ℝ)/2 ≤ ((Finset.range T).filter fun u =>
      busy S (traj S π x ω (s+u)) (ω (s+u)) (choices S π ω (s+u)) j).card) :
    ((traj S π x ω (s+T)).packets : ℝ) - (traj S π x ω s).packets ≤
      ((∑ i, S.lam i) - (∑ j, S.mu j)/2 + (n+m : ℕ)*δ)*T := by sorry
