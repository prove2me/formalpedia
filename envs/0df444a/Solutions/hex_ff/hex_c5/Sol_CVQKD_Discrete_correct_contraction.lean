-- Prove2me | solution 1 for CVQKD.Discrete.correct_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:15:37.12185+00:00
-- url     : https://prove2.me/submissions/5e020152-9e81-408b-81cb-43133909df4e

import Definitions.hex_c6.hex_87.Def_CVQKD_Discrete_Matching_ErrorBranch
import Definitions.hex_d9.hex_59.Def_CVQKD_Discrete_Matching_FullData
import Definitions.hex_bd.hex_29.Def_CVQKD_Discrete_Matching_Matched
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Theorems.hex_8f.hex_02.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_mapDensity_distance_le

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
variable {Z J V Tag Key F A E : Type*} [Fintype Z] [Fintype J] [Fintype V] [Fintype Tag]
  [Fintype Key] [Fintype F] [Fintype A] [DecidableEq Tag] [DecidableEq Key] [Nonempty Key]
  [DecidableEq Z] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (R : FiniteClassicalKernel X ((Z × Z) × J))
omit [DecidableEq Z]

theorem solution {f g : X → HermitianTC E} (hf : Integrable f μ)
    (hg : Integrable g μ) (hp : ∀ᵐ x ∂μ, Positive (f x)) (hq : ∀ᵐ x ∂μ, Positive (g x)) :
    blockNorm (fun z => correctRaw R μ f z - correctRaw R μ g z) ≤
      ∫ x, ‖f x - g x‖ ∂μ := by
  refine le_trans ?_ ((correctR R).mapDensity_distance_le hf hg hp hq)
  simp only [correctRaw,blockNorm,← diagonalAssembly_sub,diagonalAssembly_norm,Fintype.sum_prod_type]
  exact le_rfl
