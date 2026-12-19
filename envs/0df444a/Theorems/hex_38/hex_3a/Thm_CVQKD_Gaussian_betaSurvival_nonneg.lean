-- Prove2me | Theorems.hex_38.hex_3a.Thm_CVQKD_Gaussian_betaSurvival_nonneg
-- name    : CVQKD.Gaussian.betaSurvival_nonneg
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:56.413677+00:00
-- url     : https://prove2.me/theorems/383ad1b2-3357-50d8-867b-d21030c87b52
-- title:
--   beta Survival nonneg (Gaussian.BetaBinomial)
-- statement:
--   In the `CVQKD.Gaussian.BetaBinomial` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Gaussian.betaSurvival_nonneg`) establishes the formalized property **beta Survival nonneg** within the Gaussian de Finetti scalar tail bounds, regularized beta integrals, and coherent-state mixtures framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 1 definition bundle and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Gaussian.betaSurvival_nonneg` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Gaussian.betaSurvival_nonneg {n : ℕ} (hn : 4 ≤ n) (j : ℕ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : 0 ≤ betaSurvival n j η`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Gaussian/BetaBinomial.lean#L191-L193

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial

noncomputable section
open MeasureTheory Set Polynomial
open scoped BigOperators
open CVQKD
open CVQKD.Gaussian

theorem CVQKD.Gaussian.betaSurvival_nonneg {n : ℕ} (hn : 4 ≤ n) (j : ℕ) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : 0 ≤ betaSurvival n j η := by sorry
