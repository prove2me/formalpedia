-- Prove2me | Theorems.hex_3b.hex_9e.Thm_AirrW2CliffordJump_controlled_periodicity_lower_bound
-- name    : AirrW2CliffordJump.controlled_periodicity_lower_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:43:32.404338+00:00
-- url     : https://prove2.me/theorems/3b9e9e4a-f875-5efc-964b-ab3e61cc3fb2
-- title:
--   Universal Periodicity Lower Bound $\ell_{n+1}(CU) \ge m(U) + 2$
-- statement:
--   Warm-up: if $U \in U(2^n)$ satisfies $U^{2^{m-1}} \notin \mathcal{P}_n$ ($m \ge 1$), then $CU \notin \mathcal{C}_{m+1}(n+1)$.
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-4Z1A3S8MS68DYT0X`](https://airr.science/papers/ARR-2026-4Z1A3S8MS68DYT0X/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-4Z1A3S8MS68DYT0X, https://airr.science/papers/ARR-2026-4Z1A3S8MS68DYT0X/

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Definitions.hex_29.hex_9c.Def_AirrW2CliffordJump

open Matrix
open AirrW2CliffordJump

theorem AirrW2CliffordJump.controlled_periodicity_lower_bound (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hU : IsUnitary U) (hpow : ¬ IsPauli n (U ^ (2 ^ (m - 1)))) :
    ¬ InClifford (n + 1) (m + 1) (ctrlGate U) := by sorry
