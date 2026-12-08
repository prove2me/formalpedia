-- Prove2me | solution 1 for GlobalTheory.T.adelic_vector_integral_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:02:35.508124+00:00
-- url     : https://prove2.me/submissions/d561fcbb-7310-4d0f-b8f6-2df0a26ee6b7

import Mathlib
import Definitions.hex_27.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicVectorIntegralProduct
import Definitions.hex_91.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowMulRowGLInv
import Definitions.hex_fb.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicVectorIntegralProductStatement
import Theorems.hex_8e.hex_9f.Thm_GlobalTheory_CompanionTheory_CutOff_Split_integral_split
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows PositivityTheory.AdelicQuotientData GroundTheory.Automorphic.FourierWhittaker GlobalTheory.CompanionTheory.CutOff
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ} (A : (Fin k → Cinf E) → ℂ) (B : (Fin k → Af E) → ℂ), ∫ y, A (fun i => pInf E (y i)) * B (fun i => pFin E (y i)) ∂vecMeasure E (Fin k) = (∫ x, A x ∂nuInf E k) * ∫ f, B f ∂nuFin E k := by
  first | exact @GlobalTheory.CompanionTheory.CutOff.Split.integral_split | exact GlobalTheory.CompanionTheory.CutOff.Split.integral_split | (intros; apply GlobalTheory.CompanionTheory.CutOff.Split.integral_split <;> assumption)
end _root_.GlobalTheory.T
