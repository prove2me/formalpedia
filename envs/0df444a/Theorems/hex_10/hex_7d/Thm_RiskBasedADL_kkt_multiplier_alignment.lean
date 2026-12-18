-- Prove2me | Theorems.hex_10.hex_7d.Thm_RiskBasedADL_kkt_multiplier_alignment
-- name    : RiskBasedADL.kkt_multiplier_alignment
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:36.159542+00:00
-- url     : https://prove2.me/theorems/107d0d8c-bff1-5d27-b2f9-27cf274f7815
-- title:
--   Proposition B.5 — connected interior coverage aligns the KKT multipliers with $v$
-- statement:
--   Under Assumptions 3.1, 3.2 and 3.6, let $(x^\star,\lambda^\star,\mu^\star,\nu^\star)$ satisfy the KKT system (66)–(69). Suppose $K_{\rm int}(x^\star)\ne\emptyset$ and the interior-coverage graph $G(x^\star)$ is connected. Then some $\eta^\star\in\mathbb R$ has $\lambda^{k,\star}=\eta^\star v^k$ for every $k\in K_{\rm int}(x^\star)$, and $\eta^\star=\psi'(\ell^{(v)}_i(x^\star_i))$ for every account $i$ and every $k\in F_i$.
--
--   Differences from the source:
--   - encoding: (69) 0 ∈ ∂_{xᵢ} fᵢ(x⋆ᵢ) + λ⋆ − µ⋆ᵢ + ν⋆ᵢ → µ⋆ᵢ − ν⋆ᵢ − λ⋆ is a subgradient of the convex fᵢ at x⋆ᵢ; reason: the same inclusion, written out
--   - encoding: G(x⋆) connected → any two vertices of K_int(x⋆) are joined by a path of G(x⋆); reason: with K_int(x⋆) ≠ ∅ assumed, this is connectedness of the graph on K_int(x⋆)
--   - encoding: Assumptions 3.1–3.6 (standing in Section 3.4) → Assumptions 3.1, 3.2, 3.6; 3.3 not stated separately; reason: 3.3 (p_T integrable) follows from 3.6 (p_T = pτ + ϵv, E|ϵ| < ∞); no instance changes
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Proposition B.5, p. 69

import Mathlib
import Definitions.hex_e7.hex_71.Def_RiskBasedADL_MultiAsset
import Definitions.hex_92.hex_89.Def_RiskBasedADL_SingleFactor

open MeasureTheory

namespace RiskBasedADL

/-- **Proposition B.5** (arXiv:2603.15963v2, Proposition B.5, p. 69). Let `(x⋆, λ⋆, µ⋆, ν⋆)` satisfy the KKT system
(66)–(69). If `K_int(x⋆) ≠ ∅` and the interior-coverage graph `G(x⋆)` is connected, then there is
`η⋆ ∈ ℝ` with `λ^{k,⋆} = η⋆ vᵏ` for all `k ∈ K_int(x⋆)`. Moreover, for any `i` and any `k ∈ Fᵢ`,
`η⋆ = ψ'(ℓ^(v)_i(x⋆ᵢ))`.

**Formalization Note** "Connected" is `CoverConnected`: any two vertices of `K_int(x⋆)` are joined
by a path in `G(x⋆)` (with `K_int(x⋆) ≠ ∅` this is connectedness of the graph on `K_int(x⋆)`).
Assumptions 3.1, 3.2 and 3.6 are the standing assumptions of Section 3.4 / Appendix B.6
("Assumptions 3.1–3.6"); Assumption 3.3 is implied by 3.6 (`p_T = pτ + ϵ v` with `E|ϵ| < ∞`). -/
theorem kkt_multiplier_alignment {n d : ℕ} (M : MultiAssetModel n d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (pT : Ω → Fin d → ℝ) (v : Fin d → ℝ) (ϵ : Ω → ℝ)
    (h31 : M.Assumption31) (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT)
    (xs : Fin n → Fin d → ℝ) (lam : Fin d → ℝ) (mu nu : Fin n → Fin d → ℝ)
    (hkkt : M.KKT P pT xs lam mu nu) (hne : (M.Kint v xs).Nonempty)
    (hconn : M.CoverConnected v xs) :
    ∃ η : ℝ, (∀ k ∈ M.Kint v xs, lam k = η * v k) ∧
      ∀ i, ∀ k ∈ M.interiorCoords v xs i, η = deriv (psi P ϵ) (M.factorLev v i (xs i)) := by sorry

end RiskBasedADL
