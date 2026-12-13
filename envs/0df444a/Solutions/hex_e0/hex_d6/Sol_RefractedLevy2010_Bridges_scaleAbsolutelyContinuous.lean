-- Prove2me | solution 1 for RefractedLevy2010.Bridges.scaleAbsolutelyContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:30:23.760419+00:00
-- url     : https://prove2.me/submissions/17166bcf-4ad9-4d11-af4e-a88302f88164

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_62.hex_af.Thm_RefractedLevy2010_Bridges_scaleDerivativePrimitiveExact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

private theorem acCongr (f g : ℝ → ℝ) (a b : ℝ)
    (hAC : AbsolutelyContinuousOnInterval f a b) (he : EqOn f g (uIcc a b)) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hAC ⊢
  intro ε hε
  obtain ⟨δ,hδ,hB⟩ := hAC ε hε
  refine ⟨δ,hδ,fun E hE hd => ?_⟩
  have hEq : (∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)) =
    ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg₂ dist (he (hE.1 i hi).1) (he (hE.1 i hi).2)
  exact hEq ▸ hB E hE hd

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : AbsolutelyContinuousOnInterval W a b := by
  have hb : 0 ≤ b := ha.trans hab
  have hInt (t : ℝ) (ht : 0 ≤ t) :
      IntervalIntegrable (deriv W) volume 0 t ∧
        (∫ s in (0 : ℝ)..t, deriv W s) = W t-W 0 := by
    have H := Bridges.scaleDerivativePrimitiveExact X hX q hq W hW 0 t le_rfl ht
    simpa only [zero_add,intervalIntegral.integral_of_le ht,intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      using H
  have hA (t : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => W 0) 0 t := by
    rw [absolutelyContinuousOnInterval_iff]
    exact fun ε hε => ⟨1,zero_lt_one,fun E _ _ => by simpa using hε⟩
  have hP := (hInt b hb).1.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  have hC : AbsolutelyContinuousOnInterval (fun t => W 0+(∫ s in (0 : ℝ)..t,deriv W s)) 0 b :=
    (hA b).add hP
  have hE : EqOn (fun t => W 0+(∫ s in (0 : ℝ)..t,deriv W s)) W (uIcc 0 b) := by
    intro t ht
    rw [uIcc_of_le hb] at ht
    simp only [(hInt t ht.1).2,add_sub_cancel]
  exact (acCongr _ _ 0 b hC hE).mono
    (by simpa only [uIcc_of_le hb,uIcc_of_le hab] using (Icc_subset_Icc_left ha :
      Icc a b ⊆ Icc 0 b))
