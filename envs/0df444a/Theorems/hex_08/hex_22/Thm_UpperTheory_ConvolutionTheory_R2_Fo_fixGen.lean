-- Prove2me | Theorems.hex_08.hex_22.Thm_UpperTheory_ConvolutionTheory_R2_Fo_fixGen
-- name    : UpperTheory.ConvolutionTheory.R2.Fo.fixGen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:35:19.945535+00:00
-- url     : https://prove2.me/theorems/08225353-2200-580b-b7e2-e915457c0cd9
-- title:
--   Fo: fix Gen
-- statement:
--   The Fo construction uses the fix Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/FixGen.lean#L31-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/FixGen.lean#L31-L61

import Definitions.hex_fc.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_XApply
import Definitions.hex_ed.hex_62.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_FixGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Fo
open scoped Classical

theorem UpperTheory.ConvolutionTheory.R2.Fo.fixGen :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyReal F] [IsTotallyComplex E] (D : Dat F E) (W : Weil D) Λ, ∀ φ ∈ Fix D.δ Λ, W.Om (wW F) φ ∈ Fix D.δ Λ ∧ ∀ b : A F, b.2 = 0 → W.Om (nU b) φ ∈ Fix D.δ Λ := by sorry
