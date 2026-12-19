-- Prove2me | Theorems.hex_20.hex_e6.Thm_CVQKD_SecondSimplification_sourceTraceLimit_positive
-- name    : CVQKD.SecondSimplification.sourceTraceLimit_positive
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:18:02.243399+00:00
-- url     : https://prove2.me/theorems/20e63a01-a050-58ac-b58a-bafd7117f477
-- title:
--   source Trace Limit positive (SecondSimplification.SourceLimit)
-- statement:
--   In the `CVQKD.SecondSimplification.SourceLimit` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.SecondSimplification.sourceTraceLimit_positive`) establishes the formalized property **source Trace Limit positive** within the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions framework.
--
--   Module context: The actual finite-ancillary outputs define a positive trace-one limit in the genuine Hermitian trace norm. Only the source vector's squared-summable coefficients enter this construction and its conditional identity.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 1, importing 7 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.SecondSimplification.sourceTraceLimit_positive` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.SecondSimplification.sourceTraceLimit_positive (n : ℕ) (p : Parameter) (N : SchrodingerCPTP (Space (Fin n)) G) : Positive (sourceTraceLimit n p N)`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/SourceLimit.lean#L40-L45

import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_3b.hex_fb.Def_CVQKD_SecondSimplification_SourceFinite
import Definitions.hex_cc.hex_87.Def_CVQKD_SecondSimplification_SourceLimit
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
/-! The actual finite-ancillary outputs define a positive trace-one limit in
the genuine Hermitian trace norm. Only the source vector's squared-summable
coefficients enter this construction and its conditional identity. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open Filter TopologicalSpace
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Channels CVQKD.Fock CVQKD.Purification CVQKD.Parallel.SourceReplacement CVQKD.VirtualSymmetry CVQKD.Heterodyne ContinuousLinearMap
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [SeparableSpace G]

theorem CVQKD.SecondSimplification.sourceTraceLimit_positive (n : ℕ) (p : Parameter)
    (N : SchrodingerCPTP (Space (Fin n)) G) : Positive (sourceTraceLimit n p N) := by sorry
