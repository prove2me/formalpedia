-- Prove2me | Theorems.hex_25.hex_46.Thm_UpperTheory_prodFn_isLocallyConstant_hasCompactSupport
-- name    : UpperTheory.prodFn_isLocallyConstant_hasCompactSupport
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:53:44.598569+00:00
-- url     : https://prove2.me/theorems/25461faf-92e6-57b8-b51c-8721a95e38ef
-- title:
--   Upper Theory: prod Fn is Locally Constant has Compact Support
-- statement:
--   The Upper Theory construction uses the prod Fn is Locally Constant has Compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/ProdFnIsLocallyConstantHasCompactSupport.lean#L69-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/ProdFnIsLocallyConstantHasCompactSupport.lean#L69-L98

import Definitions.hex_22.hex_6f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_MeasureConditions_Cnd
import Definitions.hex_56.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensEProd
import Definitions.hex_89.hex_b7.Def_Development_AutomorphicArithmetic_AdelicGluing_ProdFnIsLocallyConstantHasCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM
open UpperTheory.ConvolutionTheory.GM.TE

theorem UpperTheory.prodFn_isLocallyConstant_hasCompactSupport :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (v : Pl F) (h : ∀ w : PlacesOver E v, GL (Fin n) (w.1.adicCompletion E) → ℂ),
        (∀ w, IsLocallyConstant (h w) ∧ HasCompactSupport (h w)) →
        IsLocallyConstant (prodFn h) ∧ HasCompactSupport (prodFn h) := by sorry
