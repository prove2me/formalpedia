-- Prove2me | Theorems.hex_3f.hex_61.Thm_CVQKD_Parallel_Extraction_manuscript_key_length_pa_bound
-- name    : CVQKD.Parallel.Extraction.manuscript_key_length_pa_bound
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:08.913143+00:00
-- url     : https://prove2.me/theorems/3f619a7d-5a6f-557f-9eb1-7baca8a108b3
-- title:
--   manuscript key length pa bound (Parallel.Extraction.Composition)
-- statement:
--   In the `CVQKD.Parallel.Extraction.Composition` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Parallel.Extraction.manuscript_key_length_pa_bound`) establishes the following result: Exact scalar specialization to v0.5: L=2^(2n), A=c_dF*2^b0. This proves no optical, parameter-estimation, or reconciliation premise.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 5 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Extraction.manuscript_key_length_pa_bound` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Parallel.Extraction.manuscript_key_length_pa_bound (ell n m rver : ℕ) (cdf b0 εPA : ℝ) (hcdf : 0 < cdf) (hε : 0 < εPA) (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - b0 - Real.logb 2 cdf - (m : ℝ) - (rver : ℝ) - 2 * Real.logb 2 (1 / εPA)) : (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell * ((cdf * (2 : ℝ) ^ b0) * (2 : ℝ) ^ (m + rver) / (2 : ℝ) ^ (2 * n))) ≤ εPA / 2`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Extraction/Composition.lean#L113-L126

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
/-! Approximation, removed-positive-branch cost, and conditional extraction.
No statement here establishes the pre-hashing premises for reconciliation. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [Nonempty K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Parallel.Extraction.manuscript_key_length_pa_bound (ell n m rver : ℕ) (cdf b0 εPA : ℝ)
    (hcdf : 0 < cdf) (hε : 0 < εPA)
    (hlen : (ell : ℝ) ≤ 2 * (n : ℝ) - b0 - Real.logb 2 cdf - (m : ℝ) - (rver : ℝ) -
      2 * Real.logb 2 (1 / εPA)) :
    (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell *
      ((cdf * (2 : ℝ) ^ b0) * (2 : ℝ) ^ (m + rver) / (2 : ℝ) ^ (2 * n))) ≤ εPA / 2 := by sorry
