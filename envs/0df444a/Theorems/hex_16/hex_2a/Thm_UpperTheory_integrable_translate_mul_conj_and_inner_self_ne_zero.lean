-- Prove2me | Theorems.hex_16.hex_2a.Thm_UpperTheory_integrable_translate_mul_conj_and_inner_self_ne_zero
-- name    : UpperTheory.integrable_translate_mul_conj_and_inner_self_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:49:33.357195+00:00
-- url     : https://prove2.me/theorems/162aba89-284d-500f-bff2-89b8d32b9e3a
-- title:
--   Upper Theory: integrable translate mul conj and inner self ne zero
-- statement:
--   The Upper Theory construction uses the integrable translate mul conj and inner self ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IntegrableTranslateMulConjAndInnerSelfNeZero.lean#L15-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IntegrableTranslateMulConjAndInnerSelfNeZero.lean#L15-L73

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_45.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HkSum
import Definitions.hex_15.hex_16.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegrableTranslateMulConjAndInnerSelfNeZero
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin GlobalTheory.LFun Formalism.UG Formalism.UG.P
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace UpperTheory.ConvolutionTheory.BW

theorem UpperTheory.integrable_translate_mul_conj_and_inner_self_ne_zero :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (S : Set (Pl E)) (r : ℕ) (b : Blo S r),
      (∀ g : GA E r, Integrable (fun y : RightCosetSpace (rationalGLOne E r) => b.f.1 (((Quotient.out y : normOneGL E r) : GA E r) * g) * starRingEnd ℂ (b.f.1 ((Quotient.out y : normOneGL E r) : GA E r))) (quotientMeasure (rationalGLOne E r) (mu1 E r))) ∧
      ∫ y : RightCosetSpace (rationalGLOne E r), b.f.1 ((Quotient.out y : normOneGL E r) : GA E r) * starRingEnd ℂ (b.f.1 ((Quotient.out y : normOneGL E r) : GA E r)) ∂(quotientMeasure (rationalGLOne E r) (mu1 E r)) ≠ 0 := by sorry
