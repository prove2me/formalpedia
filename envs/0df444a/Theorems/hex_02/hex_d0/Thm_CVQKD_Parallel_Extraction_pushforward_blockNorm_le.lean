-- Prove2me | Theorems.hex_02.hex_d0.Thm_CVQKD_Parallel_Extraction_pushforward_blockNorm_le
-- name    : CVQKD.Parallel.Extraction.pushforward_blockNorm_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:50.449973+00:00
-- url     : https://prove2.me/theorems/02d0d586-da1f-5ee5-a05d-5c341226f233
-- title:
--   pushforward block Norm le (Parallel.Extraction.Blocks)
-- statement:
--   In the `CVQKD.Parallel.Extraction.Blocks` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Extraction.pushforward_blockNorm_le`) establishes the formalized property **pushforward block Norm le** within the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification framework.
--
--   Module context: Finite classical blocks, with the unhalved sum of genuine block norms. The generic normed-space algebra will be instantiated with HermitianTC.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 1 definition bundle and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Extraction.pushforward_blockNorm_le` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Extraction.pushforward_blockNorm_le (h : Z → K) (x : Z → V) : blockNorm (pushforward h x) ≤ blockNorm x`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/Blocks.lean#L93-L102

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks

noncomputable section
/-! Finite classical blocks, with the unhalved sum of genuine block norms.
The generic normed-space algebra will be instantiated with HermitianTC. -/
open scoped BigOperators
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {Z K F V : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [NormedAddCommGroup V] [NormedSpace ℝ V]
omit [NormedSpace ℝ V]

theorem CVQKD.Parallel.Extraction.pushforward_blockNorm_le (h : Z → K) (x : Z → V) :
    blockNorm (pushforward h x) ≤ blockNorm x := by sorry
