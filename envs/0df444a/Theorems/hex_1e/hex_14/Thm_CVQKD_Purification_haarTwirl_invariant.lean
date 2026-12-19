-- Prove2me | Theorems.hex_1e.hex_14.Thm_CVQKD_Purification_haarTwirl_invariant
-- name    : CVQKD.Purification.haarTwirl_invariant
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:02.975094+00:00
-- url     : https://prove2.me/theorems/1e14bba3-8c49-5ae1-a8b3-be5551a825b2
-- title:
--   haar Twirl invariant (Purification.FiniteTwirl)
-- statement:
--   In the `CVQKD.Purification.FiniteTwirl` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Purification.haarTwirl_invariant`) establishes the formalized property **haar Twirl invariant** within the purification, Haar twirling, and completely positive map constructions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Purification.haarTwirl_invariant` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Purification.haarTwirl_invariant [μ.IsMulLeftInvariant] (hW : Continuous W) (V : G) (M : Matrix I I ℂ) : (W V).val * haarTwirl μ W M * (W V).valᴴ = haarTwirl μ W M`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/FiniteTwirl.lean#L102-L121

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_b4.hex_49.Def_CVQKD_Purification_FiniteConvexity
import Definitions.hex_b6.hex_b5.Def_CVQKD_Purification_FiniteTwirl
import Definitions.hex_f8.hex_d4.Def_CVQKD_Purification_HaarMeasure

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Set MeasureTheory Matrix
open CVQKD
open CVQKD.Purification
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ]
  (W : G →* Matrix.unitaryGroup I ℂ)

theorem CVQKD.Purification.haarTwirl_invariant [μ.IsMulLeftInvariant] (hW : Continuous W)
    (V : G) (M : Matrix I I ℂ) :
    (W V).val * haarTwirl μ W M * (W V).valᴴ = haarTwirl μ W M := by sorry
