-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.exponentialClockSmallPathPositiveProbabilityV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T17:57:59.814219+00:00
-- url     : https://prove2.me/submissions/7b5f2b3e-6a9d-43a4-8ec2-9f598b0a1a1a

import Theorems.hex_06.hex_14.Thm_Kyprianou_Ch06_Bridges_finiteCylindersImplyPathIndependence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- An independent exponential clock has positive probability of observing
a path which remains uniformly close to zero up to the clock. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (e : Omega → NNReal)
    (hX : ∀ t, Measurable (X t)) (he : Measurable e)
    (hzero : ∀ᵐ w ∂P, X 0 w = 0)
    (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i})
    (q : Nat → NNReal) (hq : Dense (range q))
    (eps : Real) (hε : 0 < eps) :
    0 < P {w | ∀ t : NNReal, t ≤ e w → |X t w| ≤ eps} := by
  let d (n : Nat) : NNReal := 1 / ((n+1 : Nat) : NNReal)
  have hd (n : Nat) : 0 < d n := by dsimp [d]; positivity
  have hdl : Tendsto d atTop (𝓝 0) := by
    simpa [d] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := NNReal)
  let C (n : Nat) : Set (NNReal → Real) :=
    ⋂ k : Nat, if q k < d n then {f | |f (q k)| ≤ eps} else univ
  have hC (n : Nat) : MeasurableSet (C n) := by
    apply MeasurableSet.iInter
    intro k
    split
    · have h : MeasurableSet {x : Real | |x| ≤ eps} := by
        have heq : {x : Real | |x| ≤ eps} = Icc (-eps) eps := by
          ext x
          exact (abs_le : |x| ≤ eps ↔ -eps ≤ x ∧ x ≤ eps)
        rw [heq]
        exact measurableSet_Icc
      have hm : Measurable (fun f : NNReal → Real => f (q k)) := measurable_pi_apply (q k)
      exact hm h
    · exact MeasurableSet.univ
  let path (w : Omega) (t : NNReal) := X t w
  let A (n : Nat) := path ⁻¹' C n
  have hA (n : Nat) : MeasurableSet (A n) :=
    (measurable_pi_lambda _ hX) (hC n)
  have hcover : ∀ᵐ w ∂P, w ∈ ⋃ n, A n := by
    filter_upwards [hzero,hr] with w hz hc
    obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp (hc 0) eps hε
    have ht : ∀ᶠ n in atTop, d n < δ.toNNReal :=
      (tendsto_order.mp hdl).2 _ (Real.toNNReal_pos.mpr hδ)
    obtain ⟨n,hn⟩ := ht.exists
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    change path w ∈ C n
    apply mem_iInter.mpr
    intro k
    split
    · rename_i hk
      have hdist : dist (q k) 0 < δ := by
        rw [NNReal.dist_eq]
        simp only [NNReal.coe_zero,sub_zero,abs_of_nonneg (NNReal.coe_nonneg _)]
        exact (show (q k : Real) < (δ.toNNReal : Real) from by
          exact_mod_cast hk.trans hn).trans_le (by rw [Real.coe_toNNReal _ hδ.le])
      have hh := hnear (show q k ∈ Ici (0 : NNReal) from mem_Ici.mpr (zero_le : 0 ≤ q k)) hdist
      rw [Real.dist_eq,hz,sub_zero] at hh
      exact hh.le
    · exact mem_univ _
  have hex : ∃ n, 0 < P (A n) := by
    by_contra! h
    have hnull : P (⋃ n, A n) = 0 :=
      measure_iUnion_null_iff.mpr (fun n => le_antisymm (h n) zero_le)
    have hmass : P (⋃ n, A n) = 1 := by
      rw [← measure_univ (μ := P)]
      apply measure_congr
      filter_upwards [hcover] with w hw
      change (w ∈ ⋃ n, A n) = (w ∈ (univ : Set Omega))
      exact propext ⟨fun _ => mem_univ w,fun _ => hw⟩
    exact zero_ne_one (hnull.symm.trans hmass)
  obtain ⟨n,hn⟩ := hex
  let B : Set NNReal := Iio (d n)
  have hB : MeasurableSet B := measurableSet_Iio
  have hclock : 0 < P (e ⁻¹' B) := by
    let c := d n / 2
    have hc : 0 < c := by dsimp [c]; positivity
    have hcd : c < d n := by dsimp [c]; exact half_lt_self (hd n)
    have hmass := hExp c
    have ht : P {w | c < e w} < 1 := by
      rw [hmass, ← ENNReal.ofReal_one]
      have hh : Real.exp (-p * (c : Real)) < 1 := Real.exp_lt_one_iff.mpr (by have h : 0 < p * (c : Real) := mul_pos hp (by exact_mod_cast hc); linarith)
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr hh
    have hmeas : MeasurableSet {w | c < e w} :=
      measurableSet_lt measurable_const he
    have hcomp : 0 < P ({w | c < e w}ᶜ) := by
      rw [measure_compl hmeas (measure_ne_top _ _),measure_univ]
      exact tsub_pos_iff_lt.mpr ht
    exact hcomp.trans_le (measure_mono fun w hw => (le_of_not_gt (show ¬ c < e w from hw)).trans_lt hcd)
  have hi := Kyprianou.Ch06.Bridges.finiteCylindersImplyPathIndependence
    P X e hX he hind
  have hrect := hi.measure_inter_preimage_eq_mul B (C n) hB (hC n)
  have hpos : 0 < P ((e ⁻¹' B) ∩ A n) := by
    change 0 < P ((e ⁻¹' B) ∩ path ⁻¹' C n)
    rw [hrect]
    exact ENNReal.mul_pos hclock.ne' hn.ne'
  apply hpos.trans_le
  apply measure_mono_ae
  filter_upwards [hr] with w hw hmem
  intro t ht
  have hte : t < d n := ht.trans_lt hmem.1
  by_contra! hbad
  have hcont : ContinuousWithinAt (fun u => |X u w|) (Ici t) t := (hw t).abs
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp hcont
    (|X t w|-eps) (sub_pos.mpr hbad)
  have hmin : t < min (d n) (t+δ.toNNReal) :=
    lt_min hte (lt_add_of_pos_right _ (Real.toNNReal_pos.mpr hδ))
  obtain ⟨v,⟨k,rfl⟩,htq,hqmin⟩ := hq.exists_between hmin
  have hqd : q k < d n := hqmin.trans_le (min_le_left _ _)
  have hdist : dist (q k) t < δ := by
    rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast htq.le))]
    have hh : (q k : Real) < (t : Real)+(δ.toNNReal : Real) := by
      exact_mod_cast hqmin.trans_le (min_le_right _ _)
    rw [Real.coe_toNNReal _ hδ.le] at hh
    linarith
  have hh := hnear (show q k ∈ Ici t from htq.le) hdist
  rw [Real.dist_eq,abs_lt] at hh
  have hk := mem_iInter.mp hmem.2 k
  rw [if_pos hqd] at hk
  change |X (q k) w| ≤ eps at hk
  linarith [hh.1]
