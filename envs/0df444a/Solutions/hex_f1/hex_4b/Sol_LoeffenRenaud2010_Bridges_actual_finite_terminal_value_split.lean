-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_finite_terminal_value_split
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:57:31.964392+00:00
-- url     : https://prove2.me/submissions/654df284-0910-44af-8ef1-539e6d7b1c06

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x S K : ℝ) (hx : 0 ≤ x) (D : ℝ≥0 → Ω → ℝ)
    (hi : Integrable (LoeffenRenaud2010.discountedTerminal X q x S K D) P) :
    LoeffenRenaud2010.strategyValue X q x S K D = (dividendValue X q x D : EReal) +
      (fun a : ℝ => (a : EReal)) (∫ w, LoeffenRenaud2010.discountedTerminal X q x S K D w ∂P) := by
  let Z := LoeffenRenaud2010.discountedTerminal X q x S K D
  let A := ∫⁻ w, ENNReal.ofReal (Z w) ∂P
  let B := ∫⁻ w, ENNReal.ofReal (-Z w) ∂P
  have ha : A < ⊤ := hi.lintegral_lt_top
  have hb : B < ⊤ := by simpa [B,Z,Pi.neg_apply] using hi.neg.lintegral_lt_top
  have hI : (∫ w, Z w ∂P)=A.toReal-B.toReal := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
  unfold LoeffenRenaud2010.strategyValue
  simp only [if_neg (not_lt_of_ge hx)]
  change (if B = ⊤ then ⊥ else ((dividendValue X q x D : EReal)+(A : EReal))-(B : EReal)) = _
  rw [if_neg hb.ne]
  change ((dividendValue X q x D : EReal)+(A : EReal))-(B : EReal)=
    (dividendValue X q x D : EReal)+(fun a : ℝ => (a : EReal)) (∫ w, Z w ∂P)
  dsimp only
  rw [hI,← EReal.coe_ennreal_toReal ha.ne,← EReal.coe_ennreal_toReal hb.ne,
    EReal.coe_sub]
  rw [sub_eq_add_neg,sub_eq_add_neg,add_assoc]
