-- Prove2me | Theorems.hex_31.hex_1f.Thm_RiskBasedADL_cpd_realizes_factor_targets
-- name    : RiskBasedADL.cpd_realizes_factor_targets
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:36.419132+00:00
-- url     : https://prove2.me/theorems/311f029b-2504-50e1-a24d-6223cca5f626
-- title:
--   Proposition B.8 — under connected partial deleveraging the optimum realizes the factor water-filling targets
-- statement:
--   Under Assumptions 3.1, 3.2 and 3.6, let $(x^\star,\lambda^\star,\mu^\star,\nu^\star)$ satisfy the KKT conditions (66)–(69) for (15). Suppose $x^\star$ satisfies connected partial deleveraging ($K_{\rm int}(x^\star)=K$ and $G(x^\star)$ connected), and $Q^k\ne0\Rightarrow v^k\ne0$. Then some $\eta^\star\in\mathbb R$ has, for every account $i$, $\ell^{(v)}_i(x^\star_i)\in\arg\min_{z\in[\underline\ell_i,\bar\ell_i]}\{\psi(z)-\eta^\star z\}$, equivalently $\ell^{(v)}_i(x^\star_i)=\ell^\star_i(\eta^\star)$.
--
--   Differences from the source:
--   - encoding: (69) with ∂_{xᵢ} fᵢ → subgradient inequality for the convex fᵢ; reason: the same inclusion, written out
--   - reading: "G(x⋆) is connected" (Definition B.7) → any two vertices of K_int(x⋆) are joined by a path; K_int(x⋆) = ∅ counts as connected; reason: the empty case means K = ∅, i.e. Q = 0; there every Yᵢ = {0}, any η works, and the claim is trivially true
--   - encoding: Assumptions 3.1–3.6 (standing in Section 3.4) → Assumptions 3.1, 3.2, 3.6; 3.3 not stated separately; reason: 3.3 (p_T integrable) follows from 3.6 (p_T = pτ + ϵv, E|ϵ| < ∞); no instance changes
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Proposition B.8, p. 70

import Mathlib
import Definitions.hex_e7.hex_71.Def_RiskBasedADL_MultiAsset
import Definitions.hex_92.hex_89.Def_RiskBasedADL_SingleFactor

open MeasureTheory

namespace RiskBasedADL

/-- **Proposition B.8** (arXiv:2603.15963v2, Proposition B.8, p. 70). Let `(x⋆, λ⋆, µ⋆, ν⋆)` satisfy the KKT
conditions for (15), and assume `x⋆` satisfies the connected partial deleveraging condition of
Definition B.7. Suppose further that `Qᵏ ≠ 0 ⟹ vᵏ ≠ 0`. Then there is `η⋆ ∈ ℝ` such that for every
account `i`, `ℓ^(v)_i(x⋆ᵢ) ∈ argmin_{z ∈ [ℓ_i, ℓ̄_i]} {ψ(z) − η⋆ z}`, equivalently
`ℓ^(v)_i(x⋆ᵢ) = ℓ⋆ᵢ(η⋆)`.

**Formalization Note** The KKT conditions are `KKT` ((66)–(69)), under which `x⋆` is optimal, so
`x⋆` is an optimal allocation as Definition B.7 requires. Connectedness of `G(x⋆)` is
`CoverConnected` (empty `K_int` allowed; then `K = ∅`). Assumptions 3.1, 3.2 and 3.6 are the standing assumptions of Section 3.4 / Appendix B.6
("Assumptions 3.1–3.6"); Assumption 3.3 is implied by 3.6 (`p_T = pτ + ϵ v` with `E|ϵ| < ∞`). -/
theorem cpd_realizes_factor_targets {n d : ℕ} (M : MultiAssetModel n d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (pT : Ω → Fin d → ℝ) (v : Fin d → ℝ) (ϵ : Ω → ℝ)
    (h31 : M.Assumption31) (h32 : M.Assumption32) (h36 : Assumption36 P M.pτ v ϵ pT)
    (xs : Fin n → Fin d → ℝ) (lam : Fin d → ℝ) (mu nu : Fin n → Fin d → ℝ)
    (hkkt : M.KKT P pT xs lam mu nu) (hcpd : M.CPD v xs) (hvQ : ∀ k, M.Q k ≠ 0 → v k ≠ 0) :
    ∃ η : ℝ, ∀ i, M.factorLev v i (xs i) ∈ M.targetSet P ϵ v i η ∧
      M.factorLev v i (xs i) = M.ellStar P ϵ v i η := by sorry

end RiskBasedADL
