-- Prove2me | solution 1 for RefractedLevy2010.Bridges.jointlyMeasurablePicardIteration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:22:20.753459+00:00
-- url     : https://prove2.me/submissions/fad56772-2578-426e-820f-b4786cb48ab9

import Mathlib

open MeasureTheory Set

noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (F : ℝ → Ω → ℝ) (hF : Measurable (Function.uncurry F))
    (r : ℝ → ℝ) (hr : Measurable r) (δ : ℝ) :
    ∃ C : ℕ → ℝ → Ω → ℝ,
      (∀ n, Measurable (Function.uncurry (C n))) ∧
      (∀ s ω, C 0 s ω = 0) ∧
      ∀ n s ω, C (n+1) s ω = δ * ∫ t in (0 : ℝ)..s, r (F t ω - C n t ω) := by
  classical
  let C : ℕ → ℝ → Ω → ℝ := Nat.rec
    (fun _ _ => 0) (fun _ c s ω => δ * ∫ t in (0 : ℝ)..s, r (F t ω - c t ω))
  refine ⟨C, ?_, fun _ _ => rfl, fun _ _ _ => rfl⟩
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n hn =>
    let J : (ℝ × Ω) × ℝ → ℝ := fun z =>
      if z.2 ∈ uIoc 0 z.1.1 then r (F z.2 z.1.2 - C n z.2 z.1.2) else 0
    have hP : Measurable (fun z : (ℝ × Ω) × ℝ => (z.2,z.1.2)) :=
      measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    have hG : Measurable (fun z : (ℝ × Ω) × ℝ => z.1.1) :=
      measurable_fst.comp measurable_fst
    have hLow : Measurable (fun z : (ℝ × Ω) × ℝ => min 0 z.1.1) :=
      measurable_const.min hG
    have hHigh : Measurable (fun z : (ℝ × Ω) × ℝ => max 0 z.1.1) :=
      measurable_const.max hG
    have hm : Measurable J := by
      have ht : MeasurableSet {z : (ℝ × Ω) × ℝ | z.2 ∈ uIoc 0 z.1.1} :=
        (measurableSet_lt hLow measurable_snd).inter (measurableSet_le measurable_snd hHigh)
      exact (hr.comp ((hF.comp hP).sub (hn.comp hP))).ite
        ht measurable_const
    have hInt : Measurable (fun z : ℝ × Ω => ∫ t : ℝ, J (z,t)) :=
      hm.stronglyMeasurable.integral_prod_right'.measurable
    have hJ (z : ℝ × Ω) : (∫ t : ℝ, J (z,t)) =
        ∫ t in uIoc 0 z.1, r (F t z.2 - C n t z.2) := by
      rw [← integral_indicator measurableSet_uIoc]
      rfl
    have hI : Measurable (fun z : ℝ × Ω =>
        ∫ t in uIoc 0 z.1, r (F t z.2 - C n t z.2)) :=
      (funext hJ) ▸ hInt
    have hMe : Measurable (fun z : ℝ × Ω =>
        if 0 ≤ z.1 then ∫ t in uIoc 0 z.1, r (F t z.2 - C n t z.2)
        else -(∫ t in uIoc 0 z.1, r (F t z.2 - C n t z.2))) :=
      hI.ite (measurableSet_le measurable_const measurable_fst) hI.neg
    have hIdent : (fun z : ℝ × Ω =>
         if 0 ≤ z.1 then ∫ t in uIoc 0 z.1, r (F t z.2 - C n t z.2)
         else -(∫ t in uIoc 0 z.1, r (F t z.2 - C n t z.2))) =
         fun z => ∫ t in (0 : ℝ)..z.1, r (F t z.2 - C n t z.2) := by
      funext z
      by_cases hz : 0 ≤ z.1
      · rw [if_pos hz, uIoc_of_le hz, intervalIntegral.integral_of_le hz]
      · rw [if_neg hz, uIoc_of_ge (le_of_not_ge hz), intervalIntegral.integral_of_ge (le_of_not_ge hz)]
    exact measurable_const.mul (hIdent ▸ hMe)
