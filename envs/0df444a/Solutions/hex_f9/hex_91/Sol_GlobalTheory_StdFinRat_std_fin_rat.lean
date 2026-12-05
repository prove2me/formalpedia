-- Prove2me | solution 1 for GlobalTheory.StdFinRat.std_fin_rat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:22:48.106868+00:00
-- url     : https://prove2.me/submissions/503b1c5f-057b-42b2-b0b6-5dab91e59c46

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_13.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharFiniteRationalEqExp
import Theorems.hex_dd.hex_c4.Thm_GlobalTheory_PsiNontriv_isStd_fin_rat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.StdFinRat
theorem solution : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ x : F,
    ψ (pairA F 0 (algebraMap F (Af F) x)) = Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F x : ℚ) : ℂ)) := by
  exact fun _ _ _ _ hψ x => GlobalTheory.PsiNontriv.isStd_fin_rat hψ x
