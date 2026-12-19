-- Prove2me | Theorems.hex_47.hex_64.Thm_CVQKD_Security_publicJointIdealBlocks_assembled
-- name    : CVQKD.Security.publicJointIdealBlocks_assembled
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:52.86309+00:00
-- url     : https://prove2.me/theorems/4764f1cc-3ef1-5674-9fd6-add9d8f32b79
-- title:
--   public Joint Ideal Blocks assembled (Security.ClassicalProducts)
-- statement:
--   In the `CVQKD.Security.ClassicalProducts` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Security.publicJointIdealBlocks_assembled`) establishes the formalized property **public Joint Ideal Blocks assembled** within the composable trace-distance security definitions and flagged real/ideal output states framework.
--
--   Module context: Exact regrouping of finite classical transcript blocks. These are norm and operator equalities; no public message is removed or charged a factor.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Security.publicJointIdealBlocks_assembled` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Security.publicJointIdealBlocks_assembled (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → C → HermitianTC E) (fab : F × (K × K)) : publicJointIdealBlocks p h (fun zz => diagonalAssembly (ρ zz)) fab = diagonalAssembly (fun c => publicJointIdealBlocks p h (fun zz => ρ zz c) fab)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Security/ClassicalProducts.lean#L57-L67

import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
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
omit [Fintype F]

theorem CVQKD.Security.publicJointIdealBlocks_assembled (p : F → ℝ) (h : F → Z → K)
    (ρ : Z × Z → C → HermitianTC E) (fab : F × (K × K)) :
    publicJointIdealBlocks p h (fun zz => diagonalAssembly (ρ zz)) fab =
      diagonalAssembly (fun c => publicJointIdealBlocks p h (fun zz => ρ zz c) fab) := by sorry
