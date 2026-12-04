-- Prove2me | solution 1 for iidEricksonSymmetricCriteriaV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:55:42.477171+00:00
-- url     : https://prove2.me/submissions/a62a93eb-0b88-45bd-8c80-1b5bf22f33a8

import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
import Mathlib.Probability.Independence.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch07
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution
    (hUpper : IIDMarkEricksonUpperCriterion) (hDown : IIDMarkEricksonDownCriterion)
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : Nat → Omega → Real) (hm : ∀ n, Measurable (X n))
    (hi : iIndepFun X P) (hId : ∀ n, P.map (X n) = P.map (X 0))
    (hU : HasUndefinedIIDMarkMean (P.map (X 0))) :
    let F := P.map (X 0)
    (iidPositiveRatioTest F < ⊤ →
      ∀ᵐ w ∂ P, Tendsto (fun n => iidMarkAverage X n w) atTop atBot) ∧
    (iidNegativeRatioTest F < ⊤ →
      ∀ᵐ w ∂ P, Tendsto (fun n => iidMarkAverage X n w) atTop atTop) ∧
    (iidPositiveRatioTest F = ⊤ → iidNegativeRatioTest F = ⊤ →
      ∀ᵐ w ∂ P, (∀ B : Real, ∀ N : Nat, ∃ n≥N, B < iidMarkAverage X n w) ∧
        (∀ B : Real, ∀ N : Nat, ∃ n≥N, iidMarkAverage X n w < B)) := by
  let F := P.map (X 0)
  let Y (n : Nat) (w : Omega) := -X n w
  have hYm (n : Nat) : Measurable (Y n) := (hm n).neg
  have hYi : iIndepFun Y P :=
    hi.comp (fun _ x => -x) (fun _ => measurable_id.neg)
  have hYlaw (n : Nat) : P.map (Y n) = F.map (fun x : Real => -x) := by
    change P.map ((fun x : Real => -x) ∘ X n) = _
    rw [← Measure.map_map (show Measurable (fun x : Real => -x) from measurable_id.neg) (hm n),hId n]
  have hYid (n : Nat) : P.map (Y n) = P.map (Y 0) := (hYlaw n).trans (hYlaw 0).symm
  have hUY : HasUndefinedIIDMarkMean (P.map (Y 0)) := by
    have hp : Measurable (fun x : Real => ENNReal.ofReal x) := ENNReal.measurable_ofReal
    have hn : Measurable (fun x : Real => ENNReal.ofReal (-x)) := measurable_id.neg.ennreal_ofReal
    have hneg : Measurable (fun x : Real => -x) := measurable_id.neg
    unfold HasUndefinedIIDMarkMean
    rw [hYlaw 0,lintegral_map hp hneg,lintegral_map hn hneg]
    simp only [neg_neg]
    exact ⟨hU.2,hU.1⟩
  have hmean (n : Nat) (w : Omega) : iidMarkAverage Y n w = -iidMarkAverage X n w := by
    simp [iidMarkAverage,Y,Finset.sum_neg_distrib]
  have htest : iidPositiveRatioTest (P.map (Y 0)) = iidNegativeRatioTest F := by
    rw [hYlaw 0]
    rfl
  constructor
  · exact hDown P X hm hi hId hU
  constructor
  · intro h
    have h0 := hDown P Y hYm hYi hYid hUY (htest.symm ▸ h)
    filter_upwards [h0] with w hw
    have hNeg : Tendsto (fun n => -iidMarkAverage X n w) atTop atBot := by
      simpa only [hmean] using hw
    exact tendsto_neg_atBot_iff.mp hNeg
  · intro hp hn
    have h0 := hUpper P X hm hi hId hU hp
    have h1 := hUpper P Y hYm hYi hYid hUY (htest.symm ▸ hn)
    filter_upwards [h0,h1] with w hw hy
    refine ⟨hw,?_⟩
    intro B N
    obtain ⟨n,hn,hB⟩ := hy (-B) N
    rw [hmean] at hB
    exact ⟨n,hn,by linarith⟩

