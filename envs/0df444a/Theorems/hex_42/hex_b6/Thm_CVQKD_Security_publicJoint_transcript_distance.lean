-- Prove2me | Theorems.hex_42.hex_b6.Thm_CVQKD_Security_publicJoint_transcript_distance
-- name    : CVQKD.Security.publicJoint_transcript_distance
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:32.527906+00:00
-- url     : https://prove2.me/theorems/42b67b40-d7e9-5a6e-804b-dbb0d3bb6c19
-- title:
--   public Joint transcript distance (Security.ClassicalProducts)
-- statement:
--   In the `CVQKD.Security.ClassicalProducts` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Security.publicJoint_transcript_distance`) establishes the following result: Full-transcript flat cq states agree in norm with the established nested public-seed/key representation, without any alphabet-size factor.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 5 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Security.publicJoint_transcript_distance` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Security.publicJoint_transcript_distance (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → C → HermitianTC E) : ‖diagonalAssembly (fun jc : (F × (K × K)) × C => publicJointBlocks p h (fun zz => ρ zz jc.2) jc.1) - diagonalAssembly (fun jc : (F × (K × K)) × C => publicJointIdealBlocks p h (fun zz => ρ zz jc.2) jc.1)‖ = ‖publicJointState p h (fun zz => diagonalAssembly (ρ zz)) - publicJointIdeal p h (fun zz => d...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Security/ClassicalProducts.lean#L83-L97

import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks

noncomputable section
/-! Exact regrouping of finite classical transcript blocks. These are norm
and operator equalities; no public message is removed or charged a factor. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {J C Z K F E : Type*} [Fintype J] [Fintype C] [Fintype Z]
  [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Security.publicJoint_transcript_distance (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → C → HermitianTC E) :
    ‖diagonalAssembly (fun jc : (F × (K × K)) × C =>
        publicJointBlocks p h (fun zz => ρ zz jc.2) jc.1) -
      diagonalAssembly (fun jc : (F × (K × K)) × C =>
        publicJointIdealBlocks p h (fun zz => ρ zz jc.2) jc.1)‖ =
      ‖publicJointState p h (fun zz => diagonalAssembly (ρ zz)) -
        publicJointIdeal p h (fun zz => diagonalAssembly (ρ zz))‖ := by sorry
