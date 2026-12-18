-- Prove2me | Theorems.hex_2b.hex_3a.Thm_CalibMechDesign_finiteExperimentDevice
-- name    : CalibMechDesign.finiteExperimentDevice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:12:43.815482+00:00
-- url     : https://prove2.me/theorems/2b3a3de5-ad6d-503e-b899-1b2e8c126314
-- title:
--   Realizing a finite experiment with an independent finite device
-- statement:
--   For finite state and label spaces, let $\beta_\omega$ be the desired label distribution at state $\omega$. There exists a single finite device with state-independent law $\eta$ and a labeling function $\pi$ such that
--   $$\sum_{e:\pi(\omega,e)=k}\eta(e)=\beta_\omega(k).$$
--
--   The representation supplies the persistent random device in the repeated mechanism construction.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.1, sufficiency of Theorem 3, p. 48 (PDF 49), immediately after (C.22).

import Definitions.hex_38.hex_e0.Def_CalibMechDesign_MultiAgent
open CalibMechDesign Finset

theorem CalibMechDesign.finiteExperimentDevice {Ω K : Type*} [Fintype Ω] [Fintype K] [DecidableEq K] (β : Ω → K → ℝ)
    (hβ : ∀ ω, β ω ∈ stdSimplex ℝ K) :
    ∃ (n : ℕ) (η : Fin n → ℝ) (π : Ω → Fin n → K), η ∈ stdSimplex ℝ (Fin n) ∧
      ∀ ω k, (∑ e, if π ω e = k then η e else 0) = β ω k := by sorry
