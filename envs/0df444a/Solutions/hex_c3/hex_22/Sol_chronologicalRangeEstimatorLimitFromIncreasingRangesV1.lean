-- Prove2me | solution 1 for chronologicalRangeEstimatorLimitFromIncreasingRangesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:28:22.567158+00:00
-- url     : https://prove2.me/submissions/384d4b73-c796-4646-8a0d-1265b267288e

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic
open Set Filter MeasureTheory
open scoped Topology Interval
set_option autoImplicit false

private theorem strictPrefixSupOfIncreasingDenseRangeApproximationV1
    (R : ℕ → Set ℝ) (hR : Monotone R) (h0 : ∀ n, 0 ∈ R n)
    (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n => sSup (R n ∩ Iio x)) atTop
      (𝓝 (sSup (closure (⋃ n, R n) ∩ Iio x))) := by
  let S := closure (⋃ n, R n)
  let g (n : ℕ) := sSup (R n ∩ Iio x)
  let G := sSup (S ∩ Iio x)
  have hSbd : BddAbove (S ∩ Iio x) := ⟨x,fun _ hz => hz.2.le⟩
  have hRbd (n : ℕ) : BddAbove (R n ∩ Iio x) := ⟨x,fun _ hz => hz.2.le⟩
  have hRne (n : ℕ) : (R n ∩ Iio x).Nonempty := ⟨0,h0 n,hx⟩
  have hSne : (S ∩ Iio x).Nonempty := ⟨0,subset_closure (mem_iUnion.mpr ⟨0,h0 0⟩),hx⟩
  have hSub (n : ℕ) : R n ∩ Iio x ⊆ S ∩ Iio x := fun y hy =>
    ⟨subset_closure (mem_iUnion.mpr ⟨n,hy.1⟩),hy.2⟩
  have hg (n m : ℕ) (hnm : n ≤ m) : g n ≤ g m :=
    csSup_le_csSup (hRbd m) (hRne n) (fun _ hy => ⟨hR hnm hy.1,hy.2⟩)
  have hgG (n : ℕ) : g n ≤ G := csSup_le_csSup hSbd (hRne n) (hSub n)
  change Tendsto g atTop (𝓝 G)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨y,hy,hay⟩ := exists_lt_of_lt_csSup hSne ha
    have hyO : y ∈ Ioo a x := ⟨hay,hy.2⟩
    have hyN : Ioo a x ∈ 𝓝 y := isOpen_Ioo.mem_nhds hyO
    have hyC : y ∈ closure (⋃ n, R n) := hy.1
    obtain ⟨z,hzO,hzR⟩ := mem_closure_iff_nhds.mp hyC (Ioo a x) hyN
    obtain ⟨n,hn⟩ := mem_iUnion.mp hzR
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hzO.1.trans_le ((le_csSup (hRbd n) ⟨hn,hzO.2⟩).trans (hg n m hm))
  · intro a ha
    exact Eventually.of_forall (fun n => (hgG n).trans_lt ha)

private theorem strictPrefixSupMonotonePositiveRange
    (R : Set ℝ) (h0 : 0 ∈ R) (hR : R ⊆ Ici 0) :
    Monotone (fun x : ℝ => sSup (R ∩ Iio x)) := by
  intro x y hxy
  change sSup (R ∩ Iio x) ≤ sSup (R ∩ Iio y)
  have hSame (z : ℝ) (hz : z ≤ 0) : R ∩ Iio z = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (not_lt_of_ge (hz.trans (hR hv.1))) hv.2
  have hBdd (z : ℝ) : BddAbove (R ∩ Iio z) := ⟨z,fun _ hv => hv.2.le⟩
  by_cases hx : 0 < x
  · exact csSup_le_csSup (hBdd y) ⟨0,h0,hx⟩ (fun _ hz => ⟨hz.1,hz.2.trans_le hxy⟩)
  · rw [hSame x (le_of_not_gt hx),Real.sSup_empty]
    by_cases hy : 0 < y
    · exact le_csSup (hBdd y) ⟨h0,hy⟩
    · rw [hSame y (le_of_not_gt hy),Real.sSup_empty]

theorem solution
    (R : ℕ → Set ℝ) (hR : Monotone R) (h0 : ∀ n, 0 ∈ R n)
    (hPos : ∀ n, R n ⊆ Ici 0) (b q : ℝ) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    Tendsto (fun n => ∫ x in 0..b,
      q * Real.exp (-q * (x - sSup (R n ∩ Iio x)))) atTop
      (𝓝 (∫ x in 0..b, q * Real.exp (-q * (x - sSup (closure (⋃ n, R n) ∩ Iio x))))) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => q)
  · exact Eventually.of_forall (fun n => by
      have hm := (strictPrefixSupMonotonePositiveRange (R n) (h0 n) (hPos n)).measurable
      exact ((measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_id.sub hm)))).aestronglyMeasurable))
  · exact Eventually.of_forall (fun n => Eventually.of_forall (fun x hx => by
      rw [uIoc_of_le hb] at hx
      have hm : sSup (R n ∩ Iio x) ≤ x :=
        csSup_le ⟨0,h0 n,hx.1⟩ (fun _ h => h.2.le)
      have hq' : -q * (x-sSup (R n ∩ Iio x)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (sub_nonneg.mpr hm)
      rw [Real.norm_of_nonneg (mul_nonneg hq (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right hq (Real.exp_le_one_iff.mpr hq')))
  · exact intervalIntegrable_const
  · exact Eventually.of_forall (fun x hx => by
      rw [uIoc_of_le hb] at hx
      have hc : Continuous (fun z : ℝ => q * Real.exp (-q * (x-z))) := by fun_prop
      exact hc.continuousAt.tendsto.comp (strictPrefixSupOfIncreasingDenseRangeApproximationV1 R hR h0 x hx.1))
