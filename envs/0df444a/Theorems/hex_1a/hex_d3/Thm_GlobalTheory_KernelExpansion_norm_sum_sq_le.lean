-- Prove2me | Theorems.hex_1a.hex_d3.Thm_GlobalTheory_KernelExpansion_norm_sum_sq_le
-- name    : GlobalTheory.KernelExpansion.norm_sum_sq_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:18:39.417464+00:00
-- url     : https://prove2.me/theorems/1ad33b69-966f-5b0b-b7a8-3c9da7cfc4c5
-- title:
--   Kernel Expansion: norm sum sq le
-- statement:
--   The Kernel Expansion construction uses the norm sum sq le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegrablePh.lean#L132-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegrablePh.lean#L132-L142

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_82.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtAeEqContRep
import Definitions.hex_61.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalConvolutionOrthogonalProjectorProofStatement
import Definitions.hex_ab.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicKernelConvergencePropertiesStatement
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesCoefficientIntegrableMajorantStatement
import Definitions.hex_e1.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsContRepKernelIntegralCompactSupportStatement
import Definitions.hex_73.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DenseCompactlySupportedL2Statement
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoeFnSumSmulAeEq
import Definitions.hex_6c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrablePh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.KernelExpansion

theorem GlobalTheory.KernelExpansion.norm_sum_sq_le {ι : Type} [Fintype ι] (c F : ι → ℂ) :
    ‖∑ i, c i * F i‖ ^ 2 ≤ (∑ i, ‖c i‖ ^ 2) * ‖∑ i, F i * star (F i)‖ := by sorry
