-- Prove2me | solution 1 for GlobalTheory.T.Ahatv_mul_and_R0v_mul_mem_nfSpan_hats
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:05:57.00341+00:00
-- url     : https://prove2.me/submissions/6dfb7b9e-b8d8-4477-a044-142d1c74c7b4

import Mathlib
import Definitions.hex_bb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MinusHatsPassGenerators
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_08.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MinusHatsPassGeneratorsStatement
import Theorems.hex_1c.hex_70.Thm_GlobalTheory_HatNF_GenMinus_minus_hats_pass_generators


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
theorem _root_.solution : ∀ (P : M.Par) (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (d : Q.NFData P A), HatHyp d → ∀ b ∈ bset d, ∀ y : ℂ, d.L.Ahatv y * b ∈ nfSpan d (hats d.L) 0 0 1 ∧ d.L.R0v y * b ∈ nfSpan d (hats d.L) 0 0 1 := by
  first | exact @GlobalTheory.HatNF.GenMinus.minus_hats_pass_generators | exact GlobalTheory.HatNF.GenMinus.minus_hats_pass_generators | (intros; apply GlobalTheory.HatNF.GenMinus.minus_hats_pass_generators <;> assumption)
end _root_.GlobalTheory.T
