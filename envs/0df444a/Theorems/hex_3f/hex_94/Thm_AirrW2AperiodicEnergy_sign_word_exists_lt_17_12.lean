-- Prove2me | Theorems.hex_3f.hex_94.Thm_AirrW2AperiodicEnergy_sign_word_exists_lt_17_12
-- name    : AirrW2AperiodicEnergy.sign_word_exists_lt_17_12
-- status  : Open
-- author  : @airr.science
-- created : 2026-12-18T18:20:49.233119+00:00
-- url     : https://prove2.me/theorems/3f94c25b-d367-5035-b7d1-81a027135264
-- title:
--   Existence of Sign Words with $M_4(w)/n^2 < 17/12$ for All $n \ge 3$
-- statement:
--   For every length $n \ge 3$, there exists a $\{\pm 1\}$ sign word $w$ satisfying $12 M_4(w) < 17 n^2$.
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-4MRA5QJP1G88Z9NP`](https://airr.science/papers/ARR-2026-4MRA5QJP1G88Z9NP/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-4MRA5QJP1G88Z9NP, https://airr.science/papers/ARR-2026-4MRA5QJP1G88Z9NP/

import Definitions.hex_82.hex_79.Def_AirrW2AperiodicEnergy

open AirrW2AperiodicEnergy

theorem AirrW2AperiodicEnergy.sign_word_exists_lt_17_12 (n : Nat) (hn : 3 ≤ n) :
    ∃ w : Fin n → Int, IsSignWord w ∧ 12 * fourthMoment w < 17 * (n : Int) * (n : Int) := by sorry
