-- Prove2me | Theorems.hex_24.hex_0f.Thm_QAlgorithms_OptimalQLSPPaper_lemma_11
-- name    : QAlgorithms.OptimalQLSPPaper.lemma_11
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-12-10T22:47:28.264141+00:00
-- url     : https://prove2.me/theorems/240fcfc5-927a-5581-adfe-bd0dd493ee11
-- title:
--   Lemma 11 — circuit-to-matrix construction
-- statement:
--   For unitary gates $G_1,\dots,G_L$, a unit vector $\psi_0$ and $\kappa>2$: $U$ is unitary, $\|A\|\le1$, $\|A^{-1}\|\le\kappa$, the idle clock values carry probability at least $\alpha^{4L}/3$ in $A^{-1}|b\rangle$, and on each idle clock value the data register is proportional to $G_L\cdots G_1\psi_0$.
--
--   **Source.** Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1, Lemma 11, §3.1.
-- source:
--   Bravo-Prieto, Harrow, Kothari, "An Optimal Quantum Linear Systems Algorithm", arXiv:2609.35660v1

import Mathlib
import Definitions.hex_56.hex_b7.Def_QAlgorithms_OptimalQLSPPaper_HistorySystem

open scoped Matrix ComplexConjugate

attribute [local instance] Classical.propDecidable

namespace QAlgorithms.OptimalQLSPPaper

theorem lemma_11 {ι : Type} [Fintype ι] [DecidableEq ι] (L : ℕ) (hL : 0 < L)
    (G : Fin L → Matrix ι ι ℂ) (hG : ∀ l, G l ∈ Matrix.unitaryGroup ι ℂ)
    (psi0 : ι → ℂ) (hpsi : ∑ x, ‖psi0 x‖ ^ 2 = 1) (kappa : ℝ) (hk : 2 < kappa) :
    historyU G ∈ Matrix.unitaryGroup (Fin (3 * L) × ι) ℂ ∧
    specNorm (historyA G kappa) ≤ 1 ∧
    IsUnit (historyA G kappa) ∧
    specNorm (historyA G kappa)⁻¹ ≤ kappa ∧
    let v := (historyA G kappa)⁻¹ *ᵥ historyB hL psi0
    (1 - 2 / kappa) ^ (4 * L) / 3 * ∑ p, ‖v p‖ ^ 2 ≤
        ∑ p ∈ Finset.univ.filter (fun p : Fin (3 * L) × ι => IsMiddleClock p.1), ‖v p‖ ^ 2 ∧
    ∀ t : Fin (3 * L), IsMiddleClock t →
      ∃ c : ℂ, ∀ x, v (t, x) = c * circuitApply G psi0 x := by
  sorry

end QAlgorithms.OptimalQLSPPaper
