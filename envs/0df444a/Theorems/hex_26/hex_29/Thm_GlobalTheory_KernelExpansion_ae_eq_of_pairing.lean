-- Prove2me | Theorems.hex_26.hex_29.Thm_GlobalTheory_KernelExpansion_ae_eq_of_pairing
-- name    : GlobalTheory.KernelExpansion.ae_eq_of_pairing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:18:23.148905+00:00
-- url     : https://prove2.me/theorems/2629ed5b-30f3-5346-b6b7-890a799098ad
-- title:
--   Kernel Expansion: ae eq of pairing
-- statement:
--   The Kernel Expansion construction uses the ae eq of pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegrablePh.lean#L88-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IntegrablePh.lean#L88-L119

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

theorem GlobalTheory.KernelExpansion.ae_eq_of_pairing {X ι : Type} [Fintype ι] [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsLocallyFiniteMeasure μ] (k : X → ℂ) (hk : Continuous k)
    (c : ι → ℂ) (y : ι → Lp ℂ 2 μ) (F : ι → X → ℂ) (hF : ∀ i, Continuous (F i))
    (h : ∀ i, (y i : X → ℂ) =ᵐ[μ] F i)
    (hp : ∀ g ∈ compactSub μ, ∫ z, k z * (g : X → ℂ) z ∂μ = ∑ i, ⟪y i, g⟫_ℂ * c i) :
    (fun z => k z - ∑ i, c i * star (F i z)) =ᵐ[μ] 0 := by sorry
