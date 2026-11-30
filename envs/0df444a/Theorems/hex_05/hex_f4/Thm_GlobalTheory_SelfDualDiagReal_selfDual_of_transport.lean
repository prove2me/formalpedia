-- Prove2me | Theorems.hex_05.hex_f4.Thm_GlobalTheory_SelfDualDiagReal_selfDual_of_transport
-- name    : GlobalTheory.SelfDualDiagReal.selfDual_of_transport
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:49:55.987769+00:00
-- url     : https://prove2.me/theorems/05f45475-c430-51b3-a14d-50d898d56e25
-- title:
--   Self Dual Diag Real: self Dual of transport
-- statement:
--   The Self Dual Diag Real construction uses the self Dual of transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SelfDualMeasureRealDiagonal.lean#L10-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SelfDualMeasureRealDiagonal.lean#L10-L84

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_91.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversionHaarSymmForm
import Definitions.hex_07.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureRealDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory FourierTransform Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory GlobalTheory.SelfDualDiagReal

theorem GlobalTheory.SelfDualDiagReal.selfDual_of_transport {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (B : V → V → ℝ) (hs : ∀ x y, B x y = B y x) (T R : V ≃L[ℝ] E)
    (hR : ∀ x y, B x y = inner ℝ (T x) (R y)) (μ : Measure V) [hμ : μ.IsAddHaarMeasure]
    (a b : ℂ) (hab : a * b = 1) (haI : ∀ g : E → ℂ, ∫ x, g (T x) ∂μ = a * ∫ w, g w)
    (hbI : ∀ g : E → ℂ, ∫ x, g (R x) ∂μ = b * ∫ w, g w) :
    SelfDual μ (fun x y => Complex.exp (2 * Real.pi * Complex.I * ((B x y : ℝ) : ℂ))) := by sorry
