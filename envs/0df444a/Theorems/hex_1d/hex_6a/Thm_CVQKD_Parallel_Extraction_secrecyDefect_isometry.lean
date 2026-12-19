-- Prove2me | Theorems.hex_1d.hex_6a.Thm_CVQKD_Parallel_Extraction_secrecyDefect_isometry
-- name    : CVQKD.Parallel.Extraction.secrecyDefect_isometry
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:30.631125+00:00
-- url     : https://prove2.me/theorems/1d6a8b18-003f-51d5-8d00-91b055396713
-- title:
--   secrecy Defect isometry (Parallel.Extraction.Maps)
-- statement:
--   In the `CVQKD.Parallel.Extraction.Maps` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Extraction.secrecyDefect_isometry`) establishes the formalized property **secrecy Defect isometry** within the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification framework.
--
--   Module context: Common linear quantum maps and finite substochastic classical processing.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 1 definition bundle and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Extraction.secrecyDefect_isometry` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Extraction.secrecyDefect_isometry (Φ : V →ₗ[ℝ] W) (hΦ : ∀ x, ‖Φ x‖ = ‖x‖) (p : F → ℝ) (h : F → Z → K) (x : Z → V) : secrecyDefect p h (fun z => Φ (x z)) = secrecyDefect p h x`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/Maps.lean#L23-L37

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks

noncomputable section
/-! Common linear quantum maps and finite substochastic classical processing. -/
open scoped BigOperators
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {Z K F V W : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem CVQKD.Parallel.Extraction.secrecyDefect_isometry (Φ : V →ₗ[ℝ] W) (hΦ : ∀ x, ‖Φ x‖ = ‖x‖)
    (p : F → ℝ) (h : F → Z → K) (x : Z → V) :
    secrecyDefect p h (fun z => Φ (x z)) = secrecyDefect p h x := by sorry
