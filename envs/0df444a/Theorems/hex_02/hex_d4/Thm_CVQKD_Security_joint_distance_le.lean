-- Prove2me | Theorems.hex_02.hex_d4.Thm_CVQKD_Security_joint_distance_le
-- name    : CVQKD.Security.joint_distance_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:08.238397+00:00
-- url     : https://prove2.me/theorems/02d4ac7e-8752-57fe-a1c2-744ba1096bb3
-- title:
--   joint distance le (Security.FiniteKeys)
-- statement:
--   In the `CVQKD.Security.FiniteKeys` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Security.joint_distance_le`) establishes the following result: Literal joint-key security from actual correctness and Bob secrecy.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 10 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Security.joint_distance_le` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Security.joint_distance_le (ρ : K × K → HermitianTC E) (hρ : ∀ ab, Positive (ρ ab)) : (1 / 2 : ℝ) * ‖diagonalAssembly ρ - diagonalAssembly (correlatedIdeal ρ)‖ ≤ mismatchMass ρ + keyDefect (bobMarginal ρ)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Security/FiniteKeys.lean#L124-L136

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

noncomputable section
/-! Actual finite classical key blocks with arbitrary retained quantum data.
The copying operation is only an ideal comparison, never Alice's implementation.
The norm is the existing unhalved Hermitian trace norm. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {K E : Type*} [Fintype K] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Security.joint_distance_le (ρ : K × K → HermitianTC E)
    (hρ : ∀ ab, Positive (ρ ab)) :
    (1 / 2 : ℝ) * ‖diagonalAssembly ρ - diagonalAssembly (correlatedIdeal ρ)‖ ≤
      mismatchMass ρ + keyDefect (bobMarginal ρ) := by sorry
