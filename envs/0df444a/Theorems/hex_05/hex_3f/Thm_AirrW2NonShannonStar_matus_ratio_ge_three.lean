-- Prove2me | Theorems.hex_05.hex_3f.Thm_AirrW2NonShannonStar_matus_ratio_ge_three
-- name    : AirrW2NonShannonStar.matus_ratio_ge_three
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:28:06.83353+00:00
-- url     : https://prove2.me/theorems/053f7aa4-0cc4-5a7f-b68a-8746683b4743
-- title:
--   Matúš Infinite-Family Ratio Lower Bound $\rho_{\mathrm{Mat}}(s) \ge 3 > 14/5$
-- statement:
--   Every inequality in Matúš's first infinite family ($s \ge 1$) has ratio $(s^2+s+1)/s \ge 3 > 14/5$.
--
--   **Formalization Note** Proved base milestone from AIRR.SCIENCE record [`ARR-2026-2S971N6HCZ8ZRSK1`](https://airr.science/papers/ARR-2026-2S971N6HCZ8ZRSK1/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-2S971N6HCZ8ZRSK1, https://airr.science/papers/ARR-2026-2S971N6HCZ8ZRSK1/

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_a1.hex_a5.Def_AirrW2NonShannonStar

open Finset
open AirrW2NonShannonStar

theorem AirrW2NonShannonStar.matus_ratio_ge_three (s : ℕ) (hs : 1 ≤ s) :
    (14 : ℝ) / 5 < 3 ∧ (3 : ℝ) ≤ matusRatio s := by sorry
