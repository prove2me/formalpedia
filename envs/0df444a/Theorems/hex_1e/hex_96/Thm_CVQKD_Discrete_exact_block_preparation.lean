-- Prove2me | Theorems.hex_1e.hex_96.Thm_CVQKD_Discrete_exact_block_preparation
-- name    : CVQKD.Discrete.exact_block_preparation
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:45:01.055596+00:00
-- url     : https://prove2.me/theorems/1e968477-0bc7-5868-8772-3437b1a541c2
-- title:
--   exact block preparation (Discrete.Protocol.Block)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Block` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.exact_block_preparation`) establishes the formalized property **exact block preparation** within the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests framework.
--
--   Module context: Sampling a tensor power before arbitrary whole-block processing.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 4 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.exact_block_preparation` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.exact_block_preparation (r : Words n m) : ∑ k : Words n m, inner ℂ (aliceSample (samplingMap C K) r) (numberProduct k) • (sourceBlock C K n k) = (Real.sqrt (wordProb C r) : ℂ) • opticalCoherent (sent C r)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Block.lean#L99-L105

import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent

noncomputable section
/-! Sampling a tensor power before arbitrary whole-block processing. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
variable (C : Constellation m) (K : Mixing m)

theorem CVQKD.Discrete.exact_block_preparation (r : Words n m) :
    ∑ k : Words n m, inner ℂ (aliceSample (samplingMap C K) r) (numberProduct k) •
      (sourceBlock C K n k) = (Real.sqrt (wordProb C r) : ℂ) • opticalCoherent (sent C r) := by sorry
