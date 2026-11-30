-- Prove2me | solution 1 for GlobalTheory.T.hatLetters_pass_Di_gI_boundedFactors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:23:46.890205+00:00
-- url     : https://prove2.me/submissions/a1155646-19b2-46cd-899f-279943abde90

import Mathlib
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactorsStatement
import Theorems.hex_a7.hex_46.Thm_GlobalTheory_HatNF_Den_hat_den


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P : M.Par) (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (d : Q.NFData P A), HatHyp d → (∀ X ∈ hats d.L, X * d.L.Di ∈ nfSpan d (hats d.L) 1 0 1 ∧ X * TL.gI d.L ∈ nfSpan d (hats d.L) 0 1 1) ∧ (∀ b ∈ bmon d, (∀ f ∈ d.L.fns, Commute b f) ∧ Commute b d.L.Di ∧ Commute b (TL.gI d.L) ∧ star b ∈ bmon d) ∧ Commute d.L.Di (TL.gI d.L) := by
  first | exact @GlobalTheory.HatNF.Den.hat_den | exact GlobalTheory.HatNF.Den.hat_den | (intros; apply GlobalTheory.HatNF.Den.hat_den <;> assumption)
end _root_.GlobalTheory.T
