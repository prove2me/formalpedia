-- Prove2me | Theorems.hex_1c.hex_f3.Thm_SmallBufferQueues_traj_history_measurable
-- name    : SmallBufferQueues.traj_history_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:51:01.747488+00:00
-- url     : https://prove2.me/theorems/1cf3b207-ebc9-5291-8a92-620585576ea2
-- title:
--   Queue lengths and buffer occupancies are adapted to the noise history
-- statement:
--   For every measurable policy and deterministic initial state, the state after $t$ steps is observable from the noise of the first $t$ steps. More precisely, for every queue $i$ and server $j$,
--   $$
--   N_i(t)\text{ and } b_j(t)\text{ are }\mathcal H_t\text{-measurable}.
--   $$
--
--   This gives the adaptedness needed when estimating a period's drift conditionally on its starting history.
-- source:
--   Abel et al., https://arxiv.org/pdf/2502.08898v2, p. 4, model steps 1–3, and p. 5, Theorem 2 and the period potential.

import Definitions.hex_d5.hex_2e.Def_SmallBufferQueues_HasLowRegretWHP

open SmallBufferQueues MeasureTheory
open scoped unitInterval

theorem SmallBufferQueues.traj_history_measurable {n m : ℕ} (S : System n m) (π : Policy n m) (hπ : π.IsMeasurable)
    (x : State n m) (t : ℕ) :
    (∀ i, Measurable[history n m t] (fun ω => (traj S π x ω t).queue i)) ∧
    (∀ j, Measurable[history n m t] (fun ω => (traj S π x ω t).buf j)) := by sorry
