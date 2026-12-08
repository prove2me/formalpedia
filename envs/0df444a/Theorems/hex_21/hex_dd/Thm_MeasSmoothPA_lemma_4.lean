-- Prove2me | Theorems.hex_21.hex_dd.Thm_MeasSmoothPA_lemma_4
-- name    : MeasSmoothPA.lemma_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:53.733723+00:00
-- url     : https://prove2.me/theorems/21dddce7-740b-543a-a8b1-ba9f45fe1697
-- title:
--   Lemma 4 — strong duality: Primal = Dual and the primal infimum is attained when finite
-- statement:
--   **Lemma 4 (Strong duality).** Let $\rho$ be a quantum state, $\sigma\ge0$ and $\varepsilon\in[0,1)$. Assume that $\mathrm{Primal}(\rho,\sigma,\varepsilon)<\infty$. Then $\mathrm{Primal}(\rho,\sigma,\varepsilon)=\mathrm{Dual}(\rho,\sigma,\varepsilon)$, and the infimum in the definition of $\mathrm{Primal}(\rho,\sigma,\varepsilon)$ is achieved.
--
--   **Formalization Note** Attainment is stated as the existence of a Hermitian $R$ with $\|\rho-R\|_+\le\varepsilon$, $R\le\rho$ and $\|R\|_\sigma^2=\mathrm{Primal}(\rho,\sigma,\varepsilon)$. Primal and Dual are compared in $[0,\infty]$.
--
--   Differences from the source:
--   - reading: the lemma does not restate ρ, σ, ε → ρ a quantum state, σ ≥ 0, ε ∈ [0, 1); reason: Lemmas 3-6 are the steps of the proof of Theorem 2 (p. 14: 'The proof of this result will proceed step by step through a series of lemmas'), whose hypotheses these are
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Lemma 4, p. 15

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_eb.hex_1e.Def_MeasSmoothPA_Bures

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Lemma 4** (Strong duality; Regula–Tomamichel, arXiv:2603.04493v5, Lemma 4, p. 15). For a
quantum state `ρ`, an operator `σ ≥ 0` and `ε ∈ [0, 1)` with `Primal(ρ, σ, ε) < ∞`:
`Primal(ρ, σ, ε) = Dual(ρ, σ, ε)`, and the infimum defining `Primal(ρ, σ, ε)` is achieved by a
Hermitian `R` with `‖ρ - R‖₊ ≤ ε` and `R ≤ ρ`. -/
theorem lemma_4 {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hfin : primal ρ σ ε < ⊤) :
    primal ρ σ ε = dual ρ σ ε ∧
      ∃ R : Matrix d d ℂ, PrimalFeasible ρ ε R ∧ buresSq σ R = primal ρ σ ε := by sorry

end MeasSmoothPA
