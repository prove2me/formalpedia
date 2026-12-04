-- Prove2me | solution 1 for GlobalTheory.ColNorms.Unfold.card_vals_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:44:47.375435+00:00
-- url     : https://prove2.me/submissions/45947e97-8451-4d15-9b87-fba64b78749f

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_2c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantFourth
import Definitions.hex_f4.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantSecondStatement
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumModGPeriodValues
import Definitions.hex_b1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantFifth
import Theorems.hex_b1.hex_12.Thm_GlobalTheory_ColNorms_Unfold_dvd_of_intAt_div
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.Unfold
open GlobalTheory.TopStep GlobalTheory.LastSteps GlobalTheory.PadicUnfold GlobalTheory.PadicUnfold.Period
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
open Classical
namespace GlobalTheory.ColNorms.Unfold
theorem _root_.solution (hq : (Formalism.L2.Col.qOf P).Prime) (A B c : ℕ) :
    ((LocE.valsQ E (Formalism.L2.Col.qOf P) A B).filter fun a => IntAt P ((Formalism.L2.Col.qOf P : E) ^ c * a)).card ≤
      Formalism.L2.Col.qOf P ^ (B + c) := by
  have hq0 : (Formalism.L2.Col.qOf P : E) ≠ 0 := qOf_ne_zero
  rcases le_total A c with h | h
  · refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_range]
    exact Nat.pow_le_pow_right hq.pos (by omega)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    refine le_trans (Finset.card_le_card (t := (Finset.range (Formalism.L2.Col.qOf P ^ (B + c))).image
      fun j : ℕ => (j : E) / (Formalism.L2.Col.qOf P : E) ^ c) fun a ha => ?_) (Finset.card_image_le.trans (by rw [Finset.card_range]))
    obtain ⟨ha, hi⟩ := Finset.mem_filter.1 ha
    obtain ⟨i, hr, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, rfl⟩ := dvd_of_intAt_div hq d i (by
      convert hi using 1
      rw [pow_add]
      field_simp)
    refine Finset.mem_image.2 ⟨j, Finset.mem_range.2 ?_, ?_⟩
    · have := Finset.mem_range.1 hr
      rw [show c + d + B = d + (B + c) by ring, pow_add] at this
      exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
    · push_cast
      rw [pow_add]
      field_simp
end GlobalTheory.ColNorms.Unfold
