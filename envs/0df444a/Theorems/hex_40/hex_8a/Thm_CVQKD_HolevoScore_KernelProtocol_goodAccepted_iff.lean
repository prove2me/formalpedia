-- Prove2me | Theorems.hex_40.hex_8a.Thm_CVQKD_HolevoScore_KernelProtocol_goodAccepted_iff
-- name    : CVQKD.HolevoScore.KernelProtocol.goodAccepted_iff
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:25:54.169412+00:00
-- url     : https://prove2.me/theorems/408a62f6-b722-5617-9af1-373923b11a3e
-- title:
--   good Accepted iff (HolevoScore.Kernel.Base)
-- statement:
--   In the `CVQKD.HolevoScore.Kernel.Base` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.HolevoScore.KernelProtocol.goodAccepted_iff`) establishes the formalized property **good Accepted iff** within the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates framework.
--
--   Module context: Minimal deterministic statistical-test interface for the unchanged finite message, verification, and hashing construction. The physical score adapter proves every interface field from its literal acceptance rule.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 8 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.HolevoScore.KernelProtocol.goodAccepted_iff` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.HolevoScore.KernelProtocol.goodAccepted_iff (z : RawTargets n) (f : F) (p : Outcome n × Outcome n) : P.goodAccepted z p ↔ P.accepted z f p ∧ P.guess z p = some z`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Kernel/Base.lean#L87-L95

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Minimal deterministic statistical-test interface for the unchanged finite
message, verification, and hashing construction. The physical score adapter
proves every interface field from its literal acceptance rule. -/
open scoped BigOperators Classical Matrix
open MeasureTheory CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation
open CVQKD
open CVQKD.HolevoScore
open CVQKD.HolevoScore.KernelProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
    (P : KernelProtocol n m r q F)

theorem CVQKD.HolevoScore.KernelProtocol.goodAccepted_iff (z : RawTargets n) (f : F) (p : Outcome n × Outcome n) :
    P.goodAccepted z p ↔ P.accepted z f p ∧ P.guess z p = some z := by sorry
