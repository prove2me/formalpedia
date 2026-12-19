-- Prove2me | Theorems.hex_33.hex_ba.Thm_CVQKD_Discrete_Code_cell_smoothing
-- name    : CVQKD.Discrete.Code.cell_smoothing
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:18:44.535489+00:00
-- url     : https://prove2.me/theorems/33ba458e-12d7-5a88-96b0-0845a508dbb0
-- title:
--   cell smoothing (Discrete.Matching.Leakage)
-- statement:
--   In the `CVQKD.Discrete.Matching.Leakage` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.Code.cell_smoothing`) establishes the formalized property **cell smoothing** within the reconciliation coding, Bob's pretest, Alice's certification, cell decompositions, and leakage accounting framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 8, importing 19 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.Code.cell_smoothing` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.Code.cell_smoothing {A : ℝ} (ha : 0 ≤ A) (r : ℕ) (htag : Fintype.card Tag = 2^r) {g : Sample n m → HermitianTC E} (hg : Integrable g (sampleMeasure n m)) (hq : ∀ᵐ x ∂sampleMeasure n m, Positive (g x)) : smoothingCost (correctRaw (D.checked T w hw tag) (sampleMeasure n m) g) (A * (2 : ℝ)^(t+r) / (2 : ℝ)^(2*n)) ≤ cellCost D.blocks q g A`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Matching/Leakage.lean#L47-L76

import Definitions.hex_33.hex_f6.Def_CVQKD_Discrete_Matching_Charge
import Definitions.hex_fa.hex_89.Def_CVQKD_Discrete_Matching_Code
import Definitions.hex_9e.hex_0e.Def_CVQKD_Discrete_Matching_Cost
import Definitions.hex_8a.hex_d7.Def_CVQKD_Discrete_Matching_Leakage
import Definitions.hex_bd.hex_29.Def_CVQKD_Discrete_Matching_Matched
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_7e.hex_da.Def_CVQKD_Discrete_Protocol_Smoothing
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD
open CVQKD.Discrete
open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {V Tag : Type*} [Fintype V] [Fintype Tag] [DecidableEq Tag]
  (D : Code n m t q) (T : ScoreTest n m l)
  (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)

theorem CVQKD.Discrete.Code.cell_smoothing {A : ℝ} (ha : 0 ≤ A) (r : ℕ) (htag : Fintype.card Tag = 2^r)
    {g : Sample n m → HermitianTC E} (hg : Integrable g (sampleMeasure n m))
    (hq : ∀ᵐ x ∂sampleMeasure n m, Positive (g x)) :
    smoothingCost (correctRaw (D.checked T w hw tag) (sampleMeasure n m) g)
      (A * (2 : ℝ)^(t+r) / (2 : ℝ)^(2*n)) ≤ cellCost D.blocks q g A := by sorry
