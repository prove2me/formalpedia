-- Prove2me | Theorems.hex_15.hex_2a.Thm_PositivityTheory_SiegelWeilFormula_KWhit_integral_add_left_haar
-- name    : PositivityTheory.SiegelWeilFormula.KWhit.integral_add_left_haar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:26:29.889627+00:00
-- url     : https://prove2.me/theorems/152ac1a1-a5db-53a6-8ac0-a366f8692dc1
-- title:
--   KWhit: integral add left haar
-- statement:
--   The KWhit construction uses the integral add left haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/ParabolicLowerBlockZero.lean#L16-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/ParabolicLowerBlockZero.lean#L16-L39

import Definitions.hex_79.hex_7d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_WhitKOfSteps
import Definitions.hex_d6.hex_d4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_ParabolicLowerBlockZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
open PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.KWhit.integral_add_left_haar {G : Type} [MeasurableSpace G] [TopologicalSpace G] [AddGroup G] (μ : Measure G)
    [μ.IsAddHaarMeasure] (g : G) (f : G → ℂ) : ∫ x, f (g + x) ∂μ = ∫ x, f x ∂μ := by sorry
