-- Prove2me | Theorems.hex_36.hex_af.Thm_SpecBeyondKW_theorem_1_1
-- name    : SpecBeyondKW.theorem_1_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:28:37.262896+00:00
-- url     : https://prove2.me/theorems/36af3d63-5a68-5463-acef-02590c881014
-- title:
--   Theorem 1.1 — spectrum estimation with O(d²(log log d)²/(ε⁴(log d)²)) copies
-- statement:
--   There is an algorithm which, given $n$ copies of a quantum state $\rho\in\mathbb C^{d\times d}$ with spectrum $\alpha=(\alpha_1,\dots,\alpha_d)$, outputs a vector $\hat\alpha$ with $d_{TV}(\alpha,\hat\alpha)\le\varepsilon$ with probability $\ge0.99$, so long as
--   $$n=O\Big(\frac{d^2(\log\log d)^2}{\varepsilon^4(\log d)^2}\Big).$$
--   Formally: there is an absolute $C_0>0$ such that for every $d\ge2$, $\varepsilon>0$ and $n\ge C_0d^2(\ln\ln d)^2/(\varepsilon^4(\ln d)^2)$ there is a POVM on $(\mathbb C^d)^{\otimes n}$ with outcomes $\hat\alpha\in\mathbb R^d$ such that for every density matrix $\rho$, $\Pr[d_{TV}(\mathrm{spec}\,\rho,\hat\alpha)\le\varepsilon]\ge0.99$.
--
--   Differences from the source:
--   - encoding: "an algorithm given n copies" → a POVM on (ℂ^d)^{⊗n} with measurable outcomes in ℝ^d (continuous allowed), chosen before ρ (∃ E, ∀ ρ); reason: an algorithm on n copies is a measurement of ρ^{⊗n} followed by classical post-processing, which can be absorbed into the POVM
--   - encoding: "so long as n = O(f)", log → ∃ C₀ > 0 absolute, ∀ n ≥ C₀·f, natural logarithm; reason: sufficiency reading of O(·); with log base 2, (log log 2)² = 0 would claim n = 0 copies suffice for d = 2
--   - encoding: d (the bound is undefined at d = 1: log 1 = 0) → 2 ≤ d; reason: excludes only the undefined case
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Theorem 1.1, p. 4 (PDF 4)

import Mathlib
import Definitions.hex_0a.hex_5c.Def_SpecBeyondKW_Basic

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Theorem 1.1**, arXiv:2607.27117v1, p. 4. There is an absolute constant `C₀ > 0` such that for every `d ≥ 2`,
every `ε > 0` and every `n ≥ C₀ · d² (ln ln d)² / (ε⁴ (ln d)²)`, there is a measurement of `n`
copies of a state on `ℂ^d` (a POVM on `(ℂ^d)^{⊗n}` with outcomes `α̂ ∈ ℝ^d`, possibly continuous,
chosen before the state; classical post-processing is absorbed into the POVM) such that for every
mixed state `ρ ∈ ℂ^{d×d}` with spectrum `α = spec(ρ)`, `d_TV(α, α̂) ≤ ε` with probability at least
`0.99`. -/
theorem theorem_1_1 :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
      C₀ * (d : ℝ) ^ 2 * Real.log (Real.log d) ^ 2 / (ε ^ 4 * Real.log d ^ 2) ≤ n →
      ∃ E : QAlgorithms.Measurements.OperatorPOVM (Fin n → Fin d) (Fin d → ℝ),
        ∀ (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ),
          copiesLaw E ρ hρ {αhat | dTV (spec ρ) αhat ≤ ε} ≥ ENNReal.ofReal 0.99 := by sorry

end SpecBeyondKW
