-- Prove2me | Theorems.hex_21.hex_65.Thm_UpperTheory_ConvolutionTheory_H_dcoVol
-- name    : UpperTheory.ConvolutionTheory.H.dcoVol
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:48:29.419213+00:00
-- url     : https://prove2.me/theorems/2165bfba-b7d2-5685-b5ca-99ae19a2e485
-- title:
--   H: dco Vol
-- statement:
--   The H construction uses the dco Vol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/DcoVol.lean#L134-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/DcoVol.lean#L134-L158

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_c4.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_DcoVol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H

theorem UpperTheory.ConvolutionTheory.H.dcoVol :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
      [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure] (a : Fin n → ℤ), Antitone a →
      halfModulus F a ^ 2 * (μ.real (dco F a) : ℂ) = (μ.real (iwahori F n : Set (GL (Fin n) F)) : ℂ) := by sorry
