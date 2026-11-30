-- Prove2me | solution 1 for Auto.aux_reductionBracketScales_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:46:53.77508+00:00
-- url     : https://prove2.me/submissions/74a68c61-d628-4002-a14d-d5da16388933

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_a9.hex_66.Thm_Auto_aux_reductionBracketLambda_spaced
public import Theorems.hex_d1.hex_83.Thm_Auto_aux_reductionBracketPrev_spaced
public import Theorems.hex_b2.hex_f2.Thm_Auto_aux_reductionBracketMax_spaced

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData) (h : ℕ)
    (b : ReductionScaleTriple D.a × Fin 8) :
    ∀ r : Fin 2, SpacedSequence (aux_reductionBracketScales D h b r) := by
  rcases b with ⟨q, slot⟩
  intro r
  have hleft : SpacedSequence q.left := q.left_spaced
  have hright : SpacedSequence q.right := q.right_spaced
  have hprev : SpacedSequence (aux_reductionBracketPrev D) :=
    aux_reductionBracketPrev_spaced D
  have hlam : SpacedSequence (aux_reductionBracketLambda D h) :=
    aux_reductionBracketLambda_spaced D h
  have hmaxLR : SpacedSequence (aux_reductionBracketMax q.left q.right) :=
    aux_reductionBracketMax_spaced hleft hright
  have hmaxPrevLeft : SpacedSequence
      (aux_reductionBracketMax (aux_reductionBracketPrev D) q.left) :=
    aux_reductionBracketMax_spaced hprev hleft
  have hmaxPrevRight : SpacedSequence
      (aux_reductionBracketMax (aux_reductionBracketPrev D) q.right) :=
    aux_reductionBracketMax_spaced hprev hright
  have hmaxBaseLeft : SpacedSequence (aux_reductionBracketMax D.a q.left) :=
    aux_reductionBracketMax_spaced D.a_spaced hleft
  have hmaxBaseRight : SpacedSequence (aux_reductionBracketMax D.a q.right) :=
    aux_reductionBracketMax_spaced D.a_spaced hright
  by_cases hh : h = 0
  · subst h
    by_cases hu : q.orientation = 0
    · fin_cases slot <;> fin_cases r <;>
        simp only [aux_reductionBracketScales, hu, Fin.zero_eta, Fin.isValue,
          Fin.mk_one]
      all_goals assumption
    · fin_cases slot <;> fin_cases r <;>
        simp only [aux_reductionBracketScales, hu, Fin.zero_eta, Fin.isValue,
          Fin.mk_one]
      all_goals assumption
  · by_cases hu : q.orientation = 0
    · fin_cases slot <;> fin_cases r <;>
        simp only [aux_reductionBracketScales, hh, hu, Fin.zero_eta, Fin.isValue,
          Fin.mk_one]
      all_goals assumption
    · fin_cases slot <;> fin_cases r <;>
        simp only [aux_reductionBracketScales, hh, hu, Fin.zero_eta, Fin.isValue,
          Fin.mk_one]
      all_goals assumption
end Auto
