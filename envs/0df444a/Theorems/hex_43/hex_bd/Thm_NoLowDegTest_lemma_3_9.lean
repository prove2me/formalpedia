-- Prove2me | Theorems.hex_43.hex_bd.Thm_NoLowDegTest_lemma_3_9
-- name    : NoLowDegTest.lemma_3_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:49:34.823484+00:00
-- url     : https://prove2.me/theorems/43bd6a29-d217-531c-a6f3-d931ecdfadff
-- title:
--   Lemma 3.9 — a design with small $\eta_\varepsilon(P_C)$ forces $t+1$ copies
-- statement:
--   Let $q$ be prime, $n\ge1$, $C\subseteq\mathbb F_q^n$ a linear code, $t\in\mathbb N$ and $\gamma,\varepsilon\in\mathbb R$. Suppose $D_{\mathrm{tr}}(\rho^t_C,\rho^t_{\mathrm{Haar}})\le\gamma$. If $\eta_\varepsilon(P_C)<\tfrac12-\tfrac{3\gamma}2$, then every $\varepsilon$-tester for $P_C$ requires at least $t+1$ copies.
--
--   Differences from the source:
--   - encoding: n-dimensional Haar-random states, n ≥ 1 implicit → [Nonempty ι]; reason: the Haar measure on pure states of ℂ^ι needs n ≥ 1
--   - encoding: "every ε-tester requires at least T copies" → for every k and every M with IsTester (P) ε k M, T ≤ k; reason: Definition 2.1 with the infidelity distance; a tester is the accepting operator 0 ≤ M ≤ I of the two-outcome measurement
--   - encoding: η_ε(P) = Pr[max_{φ∈P} |⟨ψ|φ⟩|² ≥ 1 − ε] → Haar measure of {ψ : ∃ φ ∈ P, |⟨ψ|φ⟩|² ≥ 1 − ε}; reason: P_C is finite, so the maximum is attained and the events coincide
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Lemma 3.9, p. 13

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_66.hex_1e.Def_NoLowDegTest_Haar

set_option autoImplicit false

open Matrix ComplexOrder MeasureTheory

namespace NoLowDegTest

/-- Lemma 3.9, arXiv:2608.00265v1, p. 13: suppose `D_tr(ρ^t_C, ρ^t_Haar) ≤ γ`. If
`η_ε(P_C) < 1/2 − 3γ/2`, then every `ε`-tester for `P_C` requires at least `t + 1` copies. -/
theorem lemma_3_9 {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (t : ℕ) (γ ε : ℝ)
    (hγ : traceNorm (rho C t - rhoHaar ι t) / 2 ≤ γ) (hη : eta ι ε (PC C) < 1 / 2 - 3 * γ / 2) :
    ∀ (k : ℕ) (M : Matrix (Fin k → ι) (Fin k → ι) ℂ), IsTester (PC C) ε k M → t + 1 ≤ k := by sorry

end NoLowDegTest
