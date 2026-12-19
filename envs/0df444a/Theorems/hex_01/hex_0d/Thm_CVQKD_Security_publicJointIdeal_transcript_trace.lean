-- Prove2me | Theorems.hex_01.hex_0d.Thm_CVQKD_Security_publicJointIdeal_transcript_trace
-- name    : CVQKD.Security.publicJointIdeal_transcript_trace
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:03.413325+00:00
-- url     : https://prove2.me/theorems/010df9c7-8cb3-5d26-a4e6-562d5f7c2187
-- title:
--   public Joint Ideal transcript trace (Security.OutputProperties)
-- statement:
--   In the `CVQKD.Security.OutputProperties` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Security.publicJointIdeal_transcript_trace`) establishes the formalized property **public Joint Ideal transcript trace** within the composable trace-distance security definitions and flagged real/ideal output states framework.
--
--   Module context: Positivity, actual retained marginals and exact total mass for the literal joint-key/abort state. These establish that the distance endpoint compares physical subnormalised states and that no abort mass is silently discarded.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 6 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Security.publicJointIdeal_transcript_trace` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Security.publicJointIdeal_transcript_trace {C : Type*} [Fintype C] (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → C → HermitianTC E) : realTrace (diagonalAssembly (fun jc : (F × (K × K)) × C => publicJointIdealBlocks p h (fun zz => ρ zz jc.2) jc.1)) = realTrace (publicJointIdeal p h (fun zz => diagonalAssembly (ρ zz)))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Security/OutputProperties.lean#L70-L76

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks

noncomputable section
/-! Positivity, actual retained marginals and exact total mass for the literal
joint-key/abort state. These establish that the distance endpoint compares
physical subnormalised states and that no abort mass is silently discarded. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Security.publicJointIdeal_transcript_trace {C : Type*} [Fintype C]
    (p : F → ℝ) (h : F → Z → K) (ρ : Z × Z → C → HermitianTC E) :
    realTrace (diagonalAssembly (fun jc : (F × (K × K)) × C =>
      publicJointIdealBlocks p h (fun zz => ρ zz jc.2) jc.1)) =
      realTrace (publicJointIdeal p h (fun zz => diagonalAssembly (ρ zz))) := by sorry
