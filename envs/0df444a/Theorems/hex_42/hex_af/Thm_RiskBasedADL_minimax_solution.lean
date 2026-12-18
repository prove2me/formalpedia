-- Prove2me | Theorems.hex_42.hex_af.Thm_RiskBasedADL_minimax_solution
-- name    : RiskBasedADL.minimax_solution
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:16:47.685591+00:00
-- url     : https://prove2.me/theorems/42af8744-8a00-5a0c-bb99-10bd7cdb9c3c
-- title:
--   Proposition A.6 — $y(t^\star)$ is the unique minimax-leverage optimizer, with value $t^\star$
-- statement:
--   Under Assumptions 2.1–2.2, let $t^\star\in(0,\max_i\ell_i(0))$ satisfy $G(t^\star)=Q$ (the level of Lemma A.5 (iv)), and let $x^\star=y(t^\star)$. Then:
--   - $x^\star\in X$;
--   - $x^\star$ solves the minimax problem (7), and every solution of (7) equals $x^\star$;
--   - $\max_i\ell_i(x^\star_i)=t^\star$.
--
--   Differences from the source:
--   - encoding: maxᵢ over the accounts → ⨆ over Fin n; reason: Assumption 2.1 with Q > 0 forces n ≥ 1, so ⨆ is the maximum
--   - encoding: "let t⋆ be the unique level from Lemma A.5(iv)" → hypotheses t⋆ ∈ (0, maxᵢ ℓᵢ(0)) and G(t⋆) = Q; reason: by Lemma A.5(iv) these hypotheses characterize the level, which exists
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Proposition A.6, p. 42

import Mathlib
import Definitions.hex_c0.hex_f7.Def_RiskBasedADL_SingleAsset

namespace RiskBasedADL

/-- **Proposition A.6** (Minimax solution; arXiv:2603.15963v2, Proposition A.6, p. 42). Let `t⋆` be the unique
level of Lemma A.5 (iv) with `G(t⋆) = Q` and `x⋆ = y(t⋆)`. Then `x⋆ ∈ X`, `x⋆` is the unique
optimizer of the minimax leverage problem (7), and `maxᵢ ℓᵢ(x⋆ᵢ) = t⋆`. Assumptions 2.1–2.2 are
the standing assumptions of Section 2. -/
theorem minimax_solution {n : ℕ} (M : SingleAssetModel n) (h21 : M.Assumption21) (h22 : M.Assumption22)
    (tstar : ℝ) (ht : tstar ∈ Set.Ioo 0 M.maxLev0) (hG : M.G tstar = M.Q) :
    M.yCap tstar ∈ M.feasible ∧ M.SolvesMinimax (M.yCap tstar) ∧
      (∀ x, M.SolvesMinimax x → x = M.yCap tstar) ∧ M.maxLev (M.yCap tstar) = tstar := by sorry

end RiskBasedADL
