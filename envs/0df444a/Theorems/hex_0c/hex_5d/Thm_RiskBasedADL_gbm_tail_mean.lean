-- Prove2me | Theorems.hex_0c.hex_5d.Thm_RiskBasedADL_gbm_tail_mean
-- name    : RiskBasedADL.gbm_tail_mean
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:15:04.053881+00:00
-- url     : https://prove2.me/theorems/0c5d1c56-dd4d-549c-8ad3-4bb3aad67232
-- title:
--   Lemma A.20 — closed-form tail mean of GBM
-- statement:
--   Let $p_T=p_\tau\exp((\mu-\sigma^2/2)\Delta+\sigma\sqrt\Delta Z)$ with $Z\sim N(0,1)$, $p_\tau>0$, $\sigma>0$, $\Delta>0$ and $\beta\in(0,1)$. Let $z_\beta=\Phi^{-1}(\beta)$, let $p_\beta$ be given by (53), and let $\mu_{\rm tail}=\mathbb E[p_T\mathbf 1\{p_T\ge p_\beta\}]/(1-\beta)$. Then
--   $$\mu_{\rm tail}=\frac{p_\tau e^{\mu\Delta}\Phi(\sigma\sqrt\Delta-z_\beta)}{1-\beta}.\quad(54)$$
--
--   Differences from the source:
--   - encoding: z_β = Φ⁻¹(β) → z_β = inf{z : Φ(z) ≥ β}; reason: Φ is continuous and strictly increasing, so this is Φ⁻¹(β) for β ∈ (0, 1)
-- source:
--   Campbell, Hey, Moallemi, Nutz, Risk-Based Auto-Deleveraging, arXiv:2603.15963v2, Lemma A.20, p. 59

import Mathlib
import Definitions.hex_52.hex_e0.Def_RiskBasedADL_GBM

open MeasureTheory

namespace RiskBasedADL

/-- **Lemma A.20** (Tail mean of GBM; arXiv:2603.15963v2, Lemma A.20, p. 59). Under the GBM model (52)
(`p_T = pτ exp((µ − σ²/2)∆ + σ√∆ Z)`, `Z ∼ N(0, 1)`, `µ ∈ ℝ`, `σ > 0`, `∆ > 0`), with
`z_β = Φ⁻¹(β)`, `p_β` as in (53) and `µ_tail = E[p_T 1{p_T ≥ p_β}]/(1 − β)`,
`µ_tail = pτ e^{µ∆} Φ(σ√∆ − z_β)/(1 − β)` (54), for `β ∈ (0, 1)` and `pτ > 0`. -/
theorem gbm_tail_mean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (pT Z : Ω → ℝ) (pτ mu σ Δ β : ℝ) (hpτ : 0 < pτ) (hσ : 0 < σ) (hΔ : 0 < Δ)
    (hβ : β ∈ Set.Ioo 0 1) (hgbm : IsGBM P pT Z pτ mu σ Δ) :
    tailMean P pT (gbmPBeta pτ mu σ Δ β) β =
      pτ * Real.exp (mu * Δ) * stdNormalCdf (σ * Real.sqrt Δ - stdNormalQuantile β) / (1 - β) := by sorry

end RiskBasedADL
