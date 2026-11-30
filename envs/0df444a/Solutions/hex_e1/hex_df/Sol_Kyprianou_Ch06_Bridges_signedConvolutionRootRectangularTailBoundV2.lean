-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.signedConvolutionRootRectangularTailBoundV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:56:08.552828+00:00
-- url     : https://prove2.me/submissions/b5879ba6-3b98-4029-98b5-d3b70931ce1e

import Mathlib
import Theorems.hex_dc.hex_6f.Thm_Kyprianou_Ch06_Bridges_jointCharacteristicRootSumLawV2
import Theorems.hex_c6.hex_c7.Thm_Kyprianou_Ch06_Bridges_nonnegativeConvolutionRootSupport
import Theorems.hex_dd.hex_a9.Thm_Kyprianou_Ch06_Bridges_nonpositiveConvolutionRootSupport
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

/-- A signed sum law bounds the rectangular tail of each independent summand. -/
theorem solution (positive : Bool) (m : Nat) (hm : 0 < m)
    (mu nu : Measure (NNReal × Real))
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (hs : ∀ᵐ z ∂mu, if positive then 0 ≤ z.2 else z.2 ≤ 0)
    (hr : ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I * (↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂mu) =
      (∫ z, Complex.exp (Complex.I * (↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂nu)^m)
    (R : NNReal) :
    nu (Set.Icc 0 R ×ˢ Set.Icc (-(R : Real)) (R : Real))ᶜ ≤
    mu (Set.Icc 0 R ×ˢ Set.Icc (-(R : Real)) (R : Real))ᶜ := by
  classical
  let K : Set (NNReal × Real) := Set.Icc 0 R ×ˢ Set.Icc (-(R : Real)) (R : Real)
  have hK : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  let S (x : Fin m → NNReal × Real) : NNReal × Real := (∑ i, (x i).1, ∑ i, (x i).2)
  let Q := Measure.pi (fun _ : Fin m => nu)
  have hS : Measurable S :=
    (Finset.measurable_sum _ fun i _ => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Finset.measurable_sum _ fun i _ => measurable_snd.comp (measurable_pi_apply i))
  have hsum := Kyprianou.Ch06.Bridges.jointCharacteristicRootSumLawV2 mu nu m hr
  have hsign : ∀ᵐ z ∂nu, if positive then 0 ≤ z.2 else z.2 ≤ 0 := by
    cases positive
    · simp only [Bool.false_eq_true,if_false] at hs ⊢
      apply Kyprianou.Ch06.Bridges.nonpositiveConvolutionRootSupport m hm nu
      rw [hsum] at hs
      exact (ae_map_iff hS.aemeasurable (measurableSet_le measurable_snd measurable_const)).mp hs
    · simp only [if_true] at hs ⊢
      apply Kyprianou.Ch06.Bridges.nonnegativeConvolutionRootSupport m hm nu
      rw [hsum] at hs
      exact (ae_map_iff hS.aemeasurable (measurableSet_le measurable_const measurable_snd)).mp hs
  have hall : ∀ᵐ x ∂Q, ∀ i : Fin m, if positive then 0 ≤ (x i).2 else (x i).2 ≤ 0 := by
    rw [ae_all_iff]
    intro i
    have hmap : Q.map (fun x => x i) = nu := by
      simpa [Q, Function.eval] using Measure.pi_map_eval (fun _ : Fin m => nu) i
    have ht : MeasurableSet {z : NNReal × Real | if positive then 0 ≤ z.2 else z.2 ≤ 0} := by
      cases positive <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
        exact measurableSet_le (by fun_prop) (by fun_prop)
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable ht).mp (hmap.symm ▸ hsign)
  let i : Fin m := ⟨0,hm⟩
  have hmap : Q.map (fun x => x i) = nu := by simpa [Q, Function.eval] using Measure.pi_map_eval (fun _ : Fin m => nu) i
  have hsub : ∀ᵐ x ∂Q, x i ∈ Kᶜ → S x ∈ Kᶜ := by
    filter_upwards [hall] with x hx
    contrapose!
    intro h
    simp only [Set.mem_compl_iff, not_not] at h ⊢
    change (S x).1 ∈ Set.Icc 0 R ∧ (S x).2 ∈ Set.Icc (-(R : Real)) (R : Real) at h
    change (x i).1 ∈ Set.Icc 0 R ∧ (x i).2 ∈ Set.Icc (-(R : Real)) (R : Real)
    have ht : (x i).1 ≤ (S x).1 := Finset.single_le_sum (fun j _ => (show (0 : NNReal) ≤ (x j).1 from (x j).1.2)) (Finset.mem_univ i)
    refine ⟨⟨(x i).1.2, ht.trans h.1.2⟩,?_⟩
    cases positive
    · simp only [Bool.false_eq_true,if_false] at hx
      have hn : -(x i).2 ≤ ∑ j, -(x j).2 := Finset.single_le_sum (fun j _ => neg_nonneg.mpr (hx j)) (Finset.mem_univ i)
      rw [Finset.sum_neg_distrib] at hn
      have hle : (S x).2 ≤ (x i).2 := neg_le_neg_iff.mp hn
      exact ⟨h.2.1.trans hle,(hx i).trans (by positivity)⟩
    · simp only [if_true] at hx
      have hle : (x i).2 ≤ (S x).2 := Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
      exact ⟨(by linarith [hx i,R.2]),hle.trans h.2.2⟩
  change nu Kᶜ ≤ mu Kᶜ
  rw [← hmap,hsum,Measure.map_apply (measurable_pi_apply i) hK.compl,Measure.map_apply hS hK.compl]
  exact measure_mono_ae hsub
