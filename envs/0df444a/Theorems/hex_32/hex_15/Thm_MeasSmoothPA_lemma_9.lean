-- Prove2me | Theorems.hex_32.hex_15.Thm_MeasSmoothPA_lemma_9
-- name    : MeasSmoothPA.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:17:29.274028+00:00
-- url     : https://prove2.me/theorems/3215411d-f18f-5de5-8996-8b96d9223758
-- title:
--   Lemma 9 — one-shot inequalities (66)-(68) between $D_2^{\varepsilon,\mathbb M}$, $D_{\max}^{\varepsilon,\mathbb M}$, $D_{\max}^{\varepsilon+\delta,\mathbb M}$ and $D_H$
-- statement:
--   **Lemma 9.** For any quantum states $\rho$ and $\sigma$, any $\varepsilon\in(0,1)$, and any $\delta\in(0,1-\varepsilon)$,
--   $$D_2^{\varepsilon,\mathbb M}(\rho\|\sigma)\le D_{\max}^{\varepsilon,\mathbb M}(\rho\|\sigma)-\log\frac1{1-\varepsilon}\le D_H^{1-\varepsilon}(\rho\|\sigma)-\log\frac1{\varepsilon(1-\varepsilon)^2},\tag{66}$$
--   $$D_2^{\varepsilon,\mathbb M}(\rho\|\sigma)\ge D_H^{1-\varepsilon-\delta}(\rho\|\sigma)-\log\frac1{\delta^2},\tag{67}$$
--   $$D_2^{\varepsilon,\mathbb M}(\rho\|\sigma)\ge D_{\max}^{\varepsilon+\delta,\mathbb M}(\rho\|\sigma)-\log\frac{1-\delta}{\delta}.\tag{68}$$
--   The Lean statement allows any $\sigma\ge0$.
--
--   **Formalization Note** All four inequalities are one conjunction in `EReal`; the constants are real numbers subtracted in `EReal` ($\infty-c=\infty$).
--
--   Differences from the source:
--   - generalization: ρ and σ quantum states → ρ a quantum state and σ any operator ≥ 0; reason: every term of (66)-(68) shifts by −log c under σ ↦ cσ (c > 0), so the statement for σ ≥ 0 nonzero follows from the normalised one; at σ = 0 every divergence is +∞ and the inequalities hold; the paper itself applies Lemma 9 with σ = 𝟙_X ⊗ σ_E in Theorem 14 (p. 28). Specialising σ to states gives the printed lemma
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Lemma 9, p. 20

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Lemma 9** (Regula–Tomamichel, arXiv:2603.04493v5, Lemma 9, p. 20). For a quantum state `ρ`,
an operator `σ ≥ 0` (the paper: a quantum state), `ε ∈ (0, 1)` and `δ ∈ (0, 1 - ε)`:

* (66) `D_2^{ε,𝕄}(ρ‖σ) ≤ D_max^{ε,𝕄}(ρ‖σ) - log 1/(1-ε) ≤ D_H^{1-ε}(ρ‖σ) - log 1/(ε(1-ε)²)`;
* (67) `D_2^{ε,𝕄}(ρ‖σ) ≥ D_H^{1-ε-δ}(ρ‖σ) - log 1/δ²`;
* (68) `D_2^{ε,𝕄}(ρ‖σ) ≥ D_max^{ε+δ,𝕄}(ρ‖σ) - log (1-δ)/δ`.

All quantities in `EReal`; `log` natural. -/
theorem lemma_9 {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 - ε) :
    D2εM ε ρ σ ≤ DmaxεM ε ρ σ - ((Real.log (1 / (1 - ε)) : ℝ) : EReal) ∧
    DmaxεM ε ρ σ - ((Real.log (1 / (1 - ε)) : ℝ) : EReal) ≤
      DH (1 - ε) ρ σ - ((Real.log (1 / (ε * (1 - ε) ^ 2)) : ℝ) : EReal) ∧
    DH (1 - ε - δ) ρ σ - ((Real.log (1 / δ ^ 2) : ℝ) : EReal) ≤ D2εM ε ρ σ ∧
    DmaxεM (ε + δ) ρ σ - ((Real.log ((1 - δ) / δ) : ℝ) : EReal) ≤ D2εM ε ρ σ := by sorry

end MeasSmoothPA
