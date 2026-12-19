-- Prove2me | Theorems.hex_34.hex_7f.Thm_CVQKD_HolevoScore_KernelProtocol_goodKernel_weight
-- name    : CVQKD.HolevoScore.KernelProtocol.goodKernel_weight
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:17.260782+00:00
-- url     : https://prove2.me/theorems/347f6fc1-01b5-57d6-a521-38a333165fc9
-- title:
--   good Kernel weight (HolevoScore.Kernel.Transition)
-- statement:
--   In the `CVQKD.HolevoScore.Kernel.Transition` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.HolevoScore.KernelProtocol.goodKernel_weight`) establishes the following result: Literal good-output weights, ready for comparison with the continuous soft-density extension and finite syndrome/tag leakage.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 11 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.HolevoScore.KernelProtocol.goodKernel_weight` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.HolevoScore.KernelProtocol.goodKernel_weight (z : RawTargets n) (c : Announcement n q) (f : F) (s : Syndrome m) (t : VerificationTag r) (u v : Unit) (p : Outcome n × Outcome n) : P.goodKernel.weight (z,c,f,s,t,u,v) p = ((2 : ℝ) ^ (2*n))⁻¹ * P.seedProbability f * if P.goodAccepted z p ∧ announce n P.divisible q z p.2 = c ∧ P.syndrome z = s ∧ P.verification f z = t then 1 else 0`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Kernel/Transition.lean#L84-L104

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! A single actual trace-nonincreasing classical transition from full XYE
records to private Z and the entire pre-hashing public transcript. The raw
uniform target is private randomness; only F_ver is an independent public seed.
The same kernel is applied to the real density and its full witness. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory TopologicalSpace CVQKD.VirtualSymmetry
open CVQKD
open CVQKD.HolevoScore
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD.HolevoScore.KernelProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : KernelProtocol n m r q F)

theorem CVQKD.HolevoScore.KernelProtocol.goodKernel_weight (z : RawTargets n) (c : Announcement n q) (f : F)
    (s : Syndrome m) (t : VerificationTag r) (u v : Unit)
    (p : Outcome n × Outcome n) :
    P.goodKernel.weight (z,c,f,s,t,u,v) p =
      ((2 : ℝ) ^ (2*n))⁻¹ * P.seedProbability f *
        if P.goodAccepted z p ∧ announce n P.divisible q z p.2 = c ∧
          P.syndrome z = s ∧ P.verification f z = t then 1 else 0 := by sorry
