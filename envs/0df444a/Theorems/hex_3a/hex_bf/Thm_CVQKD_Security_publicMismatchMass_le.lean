-- Prove2me | Theorems.hex_3a.hex_bf.Thm_CVQKD_Security_publicMismatchMass_le
-- name    : CVQKD.Security.publicMismatchMass_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:06.245429+00:00
-- url     : https://prove2.me/theorems/3abf010a-be35-5989-8dc0-a57261920bf8
-- title:
--   public Mismatch Mass le (Security.PublicKeys)
-- statement:
--   In the `CVQKD.Security.PublicKeys` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Security.publicMismatchMass_le`) establishes the formalized property **public Mismatch Mass le** within the composable trace-distance security definitions and flagged real/ideal output states framework.
--
--   Module context: Common public hashing of the actual pair of raw strings. Every finite public record may remain inside the arbitrary retained Hilbert block E.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Security.publicMismatchMass_le` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Security.publicMismatchMass_le (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → K) (ρ : Z × Z → HermitianTC E) (hρ : ∀ zz, Positive (ρ zz)) : publicMismatchMass p h ρ ≤ mismatchMass ρ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Security/PublicKeys.lean#L145-L152

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
/-! Common public hashing of the actual pair of raw strings. Every finite
public record may remain inside the arbitrary retained Hilbert block E. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq Z] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem CVQKD.Security.publicMismatchMass_le (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (ρ : Z × Z → HermitianTC E)
    (hρ : ∀ zz, Positive (ρ zz)) : publicMismatchMass p h ρ ≤ mismatchMass ρ := by sorry
