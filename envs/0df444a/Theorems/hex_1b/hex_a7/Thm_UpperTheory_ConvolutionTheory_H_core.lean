-- Prove2me | Theorems.hex_1b.hex_a7.Thm_UpperTheory_ConvolutionTheory_H_core
-- name    : UpperTheory.ConvolutionTheory.H.core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T04:43:51.834904+00:00
-- url     : https://prove2.me/theorems/1ba78468-7717-5e99-976b-634b35345506
-- title:
--   H: core
-- statement:
--   The H construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/CvSmulRight.lean#L96-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/SphericalHeckeOperators/CvSmulRight.lean#L96-L176

import Definitions.hex_c5.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SymSum
import Definitions.hex_0f.hex_27.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SandId
import Definitions.hex_cd.hex_12.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_SatAvg
import Definitions.hex_22.hex_09.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_ThPMul
import Definitions.hex_fc.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_GapDom
import Definitions.hex_bb.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_VandSum
import Definitions.hex_5b.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SphericalHeckeOperators_CvSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa UpperTheory.ConvolutionTheory.H

theorem UpperTheory.ConvolutionTheory.H.core :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ)
      [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)] (μ : Measure (GL (Fin n) F)) [μ.IsHaarMeasure], μ (integralGL F n : Set (GL (Fin n) F)) = 1 →
      ∃ ν : Fin n → ℤ, ∀ r : LaurentRing n, Dom r → ∀ h : SphericalHecke μ (F := F) (n := n),
        satakeTransform μ h = symSum (monomial ν * dPol n ((qF F : ℂ))⁻¹ * r) →
        (thP μ (monomial ν * dPol n ((qF F : ℂ))⁻¹ * r) - fun x => (h : HeckeAlgebra μ) x) ∈ comm μ := by sorry
