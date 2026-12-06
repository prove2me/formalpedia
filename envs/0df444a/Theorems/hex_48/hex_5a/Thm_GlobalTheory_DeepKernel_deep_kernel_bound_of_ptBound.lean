-- Prove2me | Theorems.hex_48.hex_5a.Thm_GlobalTheory_DeepKernel_deep_kernel_bound_of_ptBound
-- name    : GlobalTheory.DeepKernel.deep_kernel_bound_of_ptBound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:20:16.612778+00:00
-- url     : https://prove2.me/theorems/485a6424-6b68-5409-84cc-c1a452f71fba
-- title:
--   Deep Kernel: deep kernel bound of pt Bound
-- statement:
--   The Deep Kernel construction uses the deep kernel bound of pt Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DeepPointKernelBoundOfPointwiseBound.lean#L22-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DeepPointKernelBoundOfPointwiseBound.lean#L22-L48

import Mathlib
import Definitions.hex_3d.hex_8b.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_RowsFinC
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_2e.hex_c4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_CuspFrame
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_3b.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_DeepKernelBound
import Definitions.hex_bf.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CuspidalFrames
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepPointBoundCuspidalIsometricIntertwinerFamilyStatement
import Definitions.hex_3e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalCuspidalIsometricIntertwinersStatement
import Definitions.hex_35.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousRowRepresentativesLowestKTypeStatement
import Definitions.hex_9d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeMultiplicityOneCountingHypothesesStatement
import Definitions.hex_6c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrablePh
import Definitions.hex_2e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KerDiagBasisIndep
import Definitions.hex_dd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountHypPAtAddQAt
import Definitions.hex_e9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DeepPointKernelBoundOfPointwiseBound
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.DeepKernel

theorem GlobalTheory.DeepKernel.deep_kernel_bound_of_ptBound : PtBound →
    (∀ (B : RowsAut) (Cg : ℝ) (n₀ : ℕ) (d : InfinitePlace B.I.F → ℝ) (p q : ℕ) (b : ℝ), 8 ≤ n₀ →
      CountHyp B Cg n₀ d p q b → FiniteDimensional ℂ (B.I.eHom B.σs B.μf B.fund B.R B.Re)) →
    GlobalTheory.IndefiniteRowSideFullHecke.DeepKernelRadiusBound.DeepKernelBound := by sorry
