-- Prove2me | Theorems.hex_0f.hex_ca.Thm_RiskBasedADL_leverage_cap_forces_buyback
-- name    : RiskBasedADL.leverage_cap_forces_buyback
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:27.973026+00:00
-- url     : https://prove2.me/theorems/0fca71af-368b-56da-8604-131d26760cc0
-- title:
--   Lemma A.4 — a leverage cap $t$ forces $x_i\ge y_i(t)$ and $Q\ge G(t)$
-- statement:
--   Under the standing Assumptions 2.1–2.2, let $x\in X$ with $\max_i\ell_i(x_i)\le t$. Then $x_i\ge y_i(t)=(q_i-(E_i/p_\tau)t)_+$ for every $i$, and $Q\ge\sum_iy_i(t)$.
--
--   Differences from the source:
--   - encoding: maxᵢ over the accounts → ⨆ over Fin n; reason: Assumption 2.1 with Q > 0 forces n ≥ 1, so ⨆ is the maximum
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Lemma A.4, p. 41

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset

namespace RiskBasedADL

/-- **Lemma A.4** (arXiv:2603.15963v2, Lemma A.4, p. 41). For any `x ∈ X`,
`maxᵢ ℓᵢ(xᵢ) ≤ t ⟹ xᵢ ≥ yᵢ(t)` for all `i` and `Q ≥ ∑ᵢ yᵢ(t)`, where
`yᵢ(t) = (qᵢ − (Eᵢ/pτ) t)₊`. Assumptions 2.1–2.2 are the standing assumptions of Section 2. -/
theorem leverage_cap_forces_buyback {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    (x : Fin n → ℝ) (hx : x ∈ M.feasible) (t : ℝ) (ht : M.maxLev x ≤ t) :
    (∀ i, M.yCap t i ≤ x i) ∧ ∑ i, M.yCap t i ≤ M.Q := by sorry

end RiskBasedADL
