-- Prove2me | solution 1 for tiltedRenewalRepresentationInheritsPotentialNonlatticeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:30:44.836005+00:00
-- url     : https://prove2.me/submissions/b2ba4d5f-fb43-4c0f-bb92-3d728a97857f

import Mathlib
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory Set Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (U : Measure ℝ) (hU : Kyprianou.Ch05.NonLatticeMeasure U) (ν : ℝ)
    (A : Measure ℝ) [IsProbabilityMeasure A] (hs : A (Iio 0) = 0)
    (hR : Kyprianou.Ch05.renewalMeasure A = Measure.dirac (0:ℝ) +
      U.withDensity (fun y => ENNReal.ofReal (Real.exp (ν*y)))) :
    Kyprianou.Ch05.NonLatticeMeasure A := by
  classical
  intro d hd hAZ
  let B : Set ℝ := {x | ∀ n : ℤ, x ≠ (n:ℝ)*d}
  change A B = 0 at hAZ
  have hB : MeasurableSet B := by
    rw [show B = ⋂ n : ℤ, ({(n:ℝ)*d} : Set ℝ)ᶜ from by ext x; simp [B]]
    exact MeasurableSet.iInter fun n => (measurableSet_singleton _).compl
  have hZero : (0:ℝ) ∉ B := by
    intro h
    exact h 0 (by simp)
  have hD : (Measure.dirac (0:ℝ)) B = 0 := by
    rw [Measure.dirac_apply' _ hB,indicator_of_notMem hZero]
  have hSub : (fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' B ⊆ (B ×ˢ univ) ∪ (univ ×ˢ B) := by
    rintro ⟨x,y⟩ hxy
    by_contra! hnot
    have hx : x ∉ B := fun hx => hnot (Or.inl ⟨hx,mem_univ _⟩)
    have hy : y ∉ B := fun hy => hnot (Or.inr ⟨mem_univ _,hy⟩)
    obtain ⟨k,hk⟩ : ∃ k : ℤ, x = (k:ℝ)*d := by simpa only [B,mem_setOf_eq,not_forall,not_not] using hx
    obtain ⟨l,hl⟩ : ∃ l : ℤ, y = (l:ℝ)*d := by simpa only [B,mem_setOf_eq,not_forall,not_not] using hy
    exact hxy (k+l) (by rw [hk,hl,Int.cast_add,add_mul])
  have hPow (n : ℕ) : renewalConvolutionPower A n B = 0 := by
    induction n with
    | zero => exact hD
    | succ n ih =>
      change Measure.map (fun z : ℝ × ℝ => z.1 + z.2) ((renewalConvolutionPower A n).prod A) B = 0
      rw [Measure.map_apply (show Measurable (fun z : ℝ × ℝ => z.1 + z.2) from measurable_fst.add measurable_snd) hB]
      apply measure_mono_null hSub
      apply measure_union_null
      · rw [Measure.prod_prod,ih,zero_mul]
      · rw [Measure.prod_prod,hAZ,mul_zero]
  have hz : renewalMeasure A B = 0 := by
    rw [renewalMeasure,Measure.sum_apply _ hB]; simp [hPow]
  rw [hR, Measure.add_apply, hD,zero_add,withDensity_apply _ hB] at hz
  have hW : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (ν*y))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_id.const_mul _))
  have hh := (lintegral_eq_zero_iff hW).mp hz
  have hw : ∀ᵐ y ∂(U.restrict B), False := hh.mono fun y hy =>
    (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos (ν*y)))) hy
  rw [ae_iff] at hw
  have hUB : U B = 0 := by
    simpa only [not_false_eq_true,setOf_true,Measure.restrict_apply MeasurableSet.univ,univ_inter] using hw
  exact hU d hd hUB
