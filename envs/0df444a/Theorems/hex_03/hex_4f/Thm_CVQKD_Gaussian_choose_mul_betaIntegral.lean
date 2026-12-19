-- Prove2me | Theorems.hex_03.hex_4f.Thm_CVQKD_Gaussian_choose_mul_betaIntegral
-- name    : CVQKD.Gaussian.choose_mul_betaIntegral
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:12.404288+00:00
-- url     : https://prove2.me/theorems/034ff427-72bb-5d1a-b977-1780f513d702
-- title:
--   choose mul beta Integral (Gaussian.BetaCancellation)
-- statement:
--   In the `CVQKD.Gaussian.BetaCancellation` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Gaussian.choose_mul_betaIntegral`) establishes the following result: The exact binomial/beta cancellation used by the manuscript radial bound. All beta integrals here are actual interval integrals.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 1 definition bundle and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Gaussian.choose_mul_betaIntegral` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Gaussian.choose_mul_betaIntegral {n : ℕ} (hn : 4 ≤ n) (j : ℕ) : ((n + j - 1).choose j : ℝ) * betaIntegral n j = (((n : ℝ) + j - 1) * ((n : ℝ) + j - 2)) / (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Gaussian/BetaCancellation.lean#L30-L54

import Definitions.hex_5c.hex_38.Def_CVQKD_Gaussian_BetaBinomial
import Mathlib.Data.Nat.Choose.Basic

noncomputable section
/-! Exact binomial/beta normalization in the manuscript's radial sector bound.
This is a scalar result using actual interval integrals; it makes no claim about
the Fock-space resolution or operator domination theorem. -/
open CVQKD
open CVQKD.Gaussian

theorem CVQKD.Gaussian.choose_mul_betaIntegral {n : ℕ} (hn : 4 ≤ n) (j : ℕ) :
    ((n + j - 1).choose j : ℝ) * betaIntegral n j =
      (((n : ℝ) + j - 1) * ((n : ℝ) + j - 2)) /
        (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3)) := by sorry
