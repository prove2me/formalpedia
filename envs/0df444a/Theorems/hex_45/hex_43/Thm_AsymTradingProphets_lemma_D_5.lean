-- Prove2me | Theorems.hex_45.hex_43.Thm_AsymTradingProphets_lemma_D_5
-- name    : AsymTradingProphets.lemma_D_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:57.918215+00:00
-- url     : https://prove2.me/theorems/4543f67f-bb54-5e07-bf9c-97efc5d953fe
-- title:
--   Lemma D.5 — Pr[X_T ≤ (T−τ)/T · B0 | X_τ ≤ 12√Γ log B + (T−τ)/T · B0] ≥ 1 − B⁻² (corrected: ξ_t indicator 1[t ≤ τ])
-- statement:
--   Lemma D.5 (arXiv:2607.01516v1, p. 31). For Algorithm 3 (on an optimal $(y^*,z^*)$ satisfying (8), $B_0\ge1$, $B\le2\Gamma$, $\Gamma\ge196\log^2B$): $\Pr\left[X_T\le\frac{T-\tau}{T}B_0\;\middle|\;X_\tau\le12\sqrt\Gamma\log B+\frac{T-\tau}{T}B_0\right]\ge1-B^{-2}$, with the conditional probability multiplied out.
--
--   Differences from the source:
--   - correction: ξ_t = -1[1 - y*_{k_t}/p(k_t) ≤ ρ_t ≤ 1] + 1[0 ≤ ρ_t ≤ z*_{k_t}/p(k_t)] · 1[t ≥ τ + 1] (p. 28) → alg3Xi uses 1[t ≤ τ] in place of 1[t ≥ τ + 1]; reason: typo: Algorithm 3 line 7 (p. 16) buys only when t ≤ τ, p. 29 states Pr[ξ_t = 1] = α_B for t ≤ τ, and the proof of Lemma D.1 uses N^+_T = N^+_τ
--   - reading: Appendix D's reductions 'B ≤ 2Γ' and 'Γ ≥ 196 log² B', assumed without loss of generality for Algorithm 3 (p. 30) → hypotheses hBΓ : B ≤ 2Γ and hΓ : 196 (log B)² ≤ Γ, with B0 ≥ 1, B0 ≤ B, (y*, z*) optimal for LPIID and (8); reason: these are the standing assumptions of Appendix D (they make τ ≥ 0); log is the natural logarithm (p. 33 uses exp(-3 log B) = B^{-3})
--   - encoding: the run of Algorithm 3 on T i.i.d. requests (pp. 16, 28-29) → the probability space Alg3Space of the types k_t (i.i.d. with law p) and the draws ρ_t (i.i.d. uniform on [0,1]); X_t, M^+_t and the profit are functions on it; reason: the type of a tuple is a bijective relabelling of the tuple, so this is the law of Algorithm 3's run; the boundary event in which ρ_t lies in both intervals has probability 0
--   - encoding: Pr[A | C] ≥ 1 - B^{-2} → Pr[A ∩ C] ≥ (1 - B^{-2}) Pr[C]; reason: equivalent when Pr[C] > 0; avoids the junk value of conditioning on a null event
--   - generalization: standing convention B ≤ B0 + T (p. 3) → not assumed (B0 ≤ T follows from (8), since α_S ≤ 1); reason: the convention is 'only for simplicity' (p. 3) and Appendix D's proofs do not use it; the source's instances are a special case
-- source:
--   arXiv:2607.01516v1, Lemma D.5, p. 31 (PDF 31)

import Mathlib
import Definitions.hex_66.hex_7f.Def_AsymTradingProphets_LargeCap
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

/-- Lemma D.5 (arXiv:2607.01516v1, p. 31). For Algorithm 3 (on an optimal `(y*, z*)` satisfying (8),
`B0 ≥ 1`, `B ≤ 2Γ`, `Γ ≥ 196 log² B`):
`Pr[X_T ≤ (T - τ)/T · B0 | X_τ ≤ 12 √Γ log B + (T - τ)/T · B0] ≥ 1 - B^{-2}`, with the conditional
probability multiplied out: `Pr[A ∩ C] ≥ (1 - B^{-2}) Pr[C]`. -/
theorem lemma_D_5 {K : ℕ} (d : FiniteTypeDist K) (T B B0 : ℕ) (hB : 1 ≤ B) (hB0 : 1 ≤ B0) (hB0B : B0 ≤ B)
    (y z : Fin K → ℝ) (hopt : d.IIDOptimal T B B0 y z) (h8 : Cond8 T B0 y z)
    (hBΓ : (B : ℝ) ≤ 2 * Gamma T y) (hΓ : 196 * Real.log B ^ 2 ≤ Gamma T y) :
    (1 - ((B : ℝ) ^ 2)⁻¹) *
        (alg3Law d T {ω | (alg3X d T B B0 y z (alg3Tau T B y).toNat ω : ℝ) ≤
          12 * Real.sqrt (Gamma T y) * Real.log B + ((T : ℝ) - alg3Tau T B y) / T * B0}).toReal ≤
      (alg3Law d T ({ω | (alg3X d T B B0 y z T ω : ℝ) ≤ ((T : ℝ) - alg3Tau T B y) / T * B0} ∩
        {ω | (alg3X d T B B0 y z (alg3Tau T B y).toNat ω : ℝ) ≤
          12 * Real.sqrt (Gamma T y) * Real.log B + ((T : ℝ) - alg3Tau T B y) / T * B0})).toReal := by sorry

end AsymTradingProphets
