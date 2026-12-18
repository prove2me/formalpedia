-- Prove2me | Theorems.hex_1e.hex_76.Thm_SmallBufferQueues_good_period_conditional_probability
-- name    : SmallBufferQueues.good_period_conditional_probability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:00:23.81121+00:00
-- url     : https://prove2.me/theorems/1e7675e1-30b0-57b9-8091-1ebdcd8d17dc
-- title:
--   A sufficiently long period is conditionally good with high probability
-- statement:
--   For every tolerance $\delta>0$ and failure probability $\eta>0$, all sufficiently large period lengths $T$ satisfy the following for every aligned period: its good-period event $G_k$ is measurable and
--   $$
--   \Pr(G_k\mid\mathcal H_{kT})\ge 1-\eta
--   $$
--   almost surely. This combines the arrival and service concentration estimates with the assumed conditional high-probability regret bound for each queue.
-- source:
--   Abel et al., https://arxiv.org/pdf/2502.08898v2, pp. 5–7, Conditions 1–3 and Lemmas 4 and 5, with the conditional interpretation of the mission.

import Definitions.hex_4e.hex_dc.Def_SmallBufferQueues_goodPeriod
import Definitions.hex_d5.hex_2e.Def_SmallBufferQueues_HasLowRegretWHP
open SmallBufferQueues Classical MeasureTheory Filter

theorem SmallBufferQueues.good_period_conditional_probability {n m : ℕ} (S : System n m) (π : Policy n m) (x : State n m)
    (hπ : π.IsMeasurable) (hreg : ∀ i, HasLowRegretWHP S π x i) (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ T : ℕ in atTop, ∀ k : ℕ,
      let G := {ω | goodPeriod S π x (k*T) T δ ω}
      MeasurableSet G ∧ ∀ᵐ ω ∂(pathLaw n m),
        1-η ≤ ((pathLaw n m)[G.indicator (fun _ => (1:ℝ)) | history n m (k*T)]) ω := by sorry
