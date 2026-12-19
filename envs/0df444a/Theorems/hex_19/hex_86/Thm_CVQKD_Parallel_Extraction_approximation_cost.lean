-- Prove2me | Theorems.hex_19.hex_86.Thm_CVQKD_Parallel_Extraction_approximation_cost
-- name    : CVQKD.Parallel.Extraction.approximation_cost
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:17:09.610434+00:00
-- url     : https://prove2.me/theorems/1986aca6-1d6d-562c-af07-ae77228baf8c
-- title:
--   approximation cost (Parallel.Extraction.Composition)
-- statement:
--   In the `CVQKD.Parallel.Extraction.Composition` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Extraction.approximation_cost`) establishes the following result: Unhalved approximation at the pre-hashing input costs d in secrecy.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 7 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Extraction.approximation_cost` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Extraction.approximation_cost (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K) (ω W : Z → HermitianTC E) (d : ℝ) (hd : blockNorm (fun z => ω z - W z) ≤ d) : secrecyDefect p h ω ≤ secrecyDefect p h W + d`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Extraction/Composition.lean#L24-L29

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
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

theorem CVQKD.Parallel.Extraction.approximation_cost (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K)
    (ω W : Z → HermitianTC E) (d : ℝ)
    (hd : blockNorm (fun z => ω z - W z) ≤ d) :
    secrecyDefect p h ω ≤ secrecyDefect p h W + d := by sorry
