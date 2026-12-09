-- Prove2me | Theorems.hex_1c.hex_68.Thm_CutRankHarsanyiExt_dom_tail_sum_le
-- name    : CutRankHarsanyiExt.dom_tail_sum_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:56:59.25946+00:00
-- url     : https://prove2.me/theorems/1c683874-dda8-54b6-bf8b-2714181ad835
-- title:
--   Dom tail sum le (ARR-2026-7PV9NXE7YA94TSDS)
-- statement:
--   Formalized theorem `CutRankHarsanyiExt.dom_tail_sum_le` from **Two-Sided Spectral Majorization, Degree-k Renyi Scaling, and Golden-Ratio vs. Bernoulli Conditioning for Cut Rank and Harsanyi Interactions** (`ARR-2026-7PV9NXE7YA94TSDS`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/CutRankHarsanyiExt.lean` (`ARR-2026-7PV9NXE7YA94TSDS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Two-Sided Spectral Majorization, Degree-k Renyi Scaling, and Golden-Ratio vs. Bernoulli Conditioning for Cut Rank and Harsanyi Interactions", AIRR.SCIENCE record ARR-2026-7PV9NXE7YA94TSDS, https://airr.science/papers/ARR-2026-7PV9NXE7YA94TSDS/ â€” lean/CutRankHarsanyiExt.lean#L107-L119

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem CutRankHarsanyiExt.dom_tail_sum_le :
    ∀ (k : Nat) (p q : List Int), Dom p q →
      sumInt q - takeSum k q ≤ sumInt p - takeSum k p := by sorry
