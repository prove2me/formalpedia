-- Prove2me | Theorems.hex_29.hex_4a.Thm_RiskBasedADL_demand_function_properties
-- name    : RiskBasedADL.demand_function_properties
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:26.58263+00:00
-- url     : https://prove2.me/theorems/294ab7d0-7748-51c5-8865-c4221621e7c0
-- title:
--   Lemma A.5 — properties of $G$; unique $t^\star\in(0,\max_i\ell_i(0))$ with $G(t^\star)=Q$
-- statement:
--   Under Assumptions 2.1–2.2 (with $Q>0$), the demand $G(t)=\sum_i(q_i-(E_i/p_\tau)t)_+$ satisfies:
--   1. $G$ is continuous and nonincreasing on $[0,\infty)$.
--   2. $G(0)=\sum_iq_i$, and $G(t)=0$ for every $t\ge\max_i\ell_i(0)$.
--   3. $G$ is strictly decreasing on the closed interval $[0,\max_i\ell_i(0)]$.
--   4. Exactly one $t^\star$ in the open interval $(0,\max_i\ell_i(0))$ has $G(t^\star)=Q$.
--
--   Differences from the source:
--   - encoding: maxᵢ over the accounts → ⨆ over Fin n; reason: Assumption 2.1 with Q > 0 forces n ≥ 1, so ⨆ is the maximum
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Lemma A.5, p. 42

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset

namespace RiskBasedADL

/-- **Lemma A.5** (arXiv:2603.15963v2, Lemma A.5, p. 42). (i) `G` is continuous and nonincreasing on `[0, ∞)`.
(ii) `G(0) = ∑ᵢ qᵢ`, and `G(t) = 0` for all `t ≥ maxᵢ ℓᵢ(0)`. (iii) `G` is strictly decreasing on
the closed interval `[0, maxᵢ ℓᵢ(0)]`. (iv) There is a unique `t⋆` in the open interval
`(0, maxᵢ ℓᵢ(0))` with `G(t⋆) = Q`. Here `G(t) = ∑ᵢ (qᵢ − (Eᵢ/pτ) t)₊`; Assumptions 2.1–2.2 and
`Q > 0` are the standing assumptions used in (iv). -/
theorem demand_function_properties {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22) :
    (ContinuousOn M.G (Set.Ici 0) ∧ AntitoneOn M.G (Set.Ici 0)) ∧
    (M.G 0 = ∑ i, M.q i ∧ ∀ t, M.maxLev0 ≤ t → M.G t = 0) ∧
    StrictAntiOn M.G (Set.Icc 0 M.maxLev0) ∧
    ∃! t, t ∈ Set.Ioo 0 M.maxLev0 ∧ M.G t = M.Q := by sorry

end RiskBasedADL
