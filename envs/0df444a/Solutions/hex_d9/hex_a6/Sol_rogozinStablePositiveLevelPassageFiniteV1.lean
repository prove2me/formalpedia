-- Prove2me | solution 1 for rogozinStablePositiveLevelPassageFiniteV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:31:33.77516+00:00
-- url     : https://prove2.me/submissions/e1243ada-c18f-4471-8a86-aa933032abde

import Theorems.hex_f6.hex_82.Thm_rogozinStrictStableWholePathScalingV1
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (alpha : ℝ) (ha : 0 < alpha) (hX : IsRealLevyProcess P X)
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ)^(1/alpha))*X 1 w ∈ B})
    (hEnter : P {w | firstEntranceTime X 0 (Ioi 0) w = 0} = 1) :
    ∀ d : ℝ, 0 < d → P {w | firstEntranceTime X 0 (Ioi d) w ≠ ⊤} = 1 := by
  let S (d : ℝ) : Set (NNReal → ℝ) :=
    ⋃ q : ℚ≥0, {f | 0 < (q:NNReal) ∧ d < f q}
  have hSm (d : ℝ) : MeasurableSet (S d) := by
    apply MeasurableSet.iUnion
    intro q
    by_cases h : 0 < (q:NNReal)
    · simp only [h,true_and]
      exact measurableSet_lt measurable_const (measurable_pi_apply _)
    · simp [h]
  let H (d : ℝ) (f : NNReal → ℝ) := ∃ t : NNReal, 0 < t ∧ d < f t
  have hRaw (d : ℝ) (f : NNReal → ℝ)
      (hf : ∀ t : NNReal, ContinuousWithinAt f (Ici t) t) : f ∈ S d ↔ H d f := by
    constructor
    · intro h
      obtain ⟨q,hq⟩ := mem_iUnion.mp h
      exact ⟨(q:NNReal),hq⟩
    · rintro ⟨t,ht,h⟩
      obtain ⟨q,hqt,_,hqr⟩ :=
        AvramDividend.Classical.avram_p4_f15_continuousWithin_positive_rational_witness
          (fun s => f s-d) t (t+1) (by simp) (sub_pos.mpr h)
          ((hf t).sub continuousWithinAt_const)
      exact mem_iUnion.mpr ⟨q,ht.trans hqt,sub_pos.mp hqr⟩
  let R (w : Ω) := fun t : NNReal => X t w
  let A (d : ℝ) := R ⁻¹' S d
  have hRm : Measurable R := measurable_pi_iff.mpr hX.1
  have hAm (d : ℝ) : MeasurableSet (A d) := hRm (hSm d)
  have hEvents (d : ℝ) : A d =ᵐ[P] {w | firstEntranceTime X 0 (Ioi d) w ≠ ⊤} := by
    filter_upwards [hX.2.2.2.2] with w hw
    apply propext
    change R w ∈ S d ↔ _
    rw [hRaw d (R w) (fun t => (hw t).1)]
    constructor
    · rintro ⟨t,ht,h⟩
      exact ne_top_of_le_ne_top WithTop.coe_ne_top
        (sInf_le ⟨t,⟨ht,by simpa only [zero_add,mem_Ioi] using h⟩,rfl⟩)
    · intro h
      by_contra he
      have hEmpty : {t : NNReal | 0 < t ∧ 0 + X t w ∈ Ioi d} = ∅ := by
        ext t
        simp only [mem_setOf_eq,mem_Ioi,zero_add,mem_empty_iff_false,iff_false]
        exact fun ht => he ⟨t,ht⟩
      apply h
      unfold firstEntranceTime
      rw [hEmpty,image_empty,sInf_empty]
  have h0 : P (A 0) = 1 := by
    rw [measure_congr (hEvents 0)]
    apply le_antisymm ((measure_mono (subset_univ _)).trans_eq (measure_univ (μ := P)))
    rw [← hEnter]
    apply measure_mono
    intro w hw
    change firstEntranceTime X 0 (Ioi 0) w = 0 at hw
    change firstEntranceTime X 0 (Ioi 0) w ≠ ⊤
    rw [hw]
    exact WithTop.zero_ne_top
  have haEq (d : ℝ) (hd : 0 < d) : P (A d) = P (A 1) := by
    let a := (d^alpha).toNNReal
    have hdA : 0 < a := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hd _)
    have haD : ((a:ℝ)^(1/alpha)) = d := by
      unfold a
      rw [Real.coe_toNNReal _ (Real.rpow_nonneg hd.le _),← Real.rpow_mul hd.le,
        show alpha*(1/alpha)=1 by field_simp [ha.ne'],Real.rpow_one]
    let V (w : Ω) (t : NNReal) := X (a*t) w
    let W (w : Ω) (t : NNReal) := d * X t w
    have hV : Measurable V := measurable_pi_iff.mpr fun t => hX.1 _
    have hW : Measurable W := measurable_pi_iff.mpr fun t => measurable_const.mul (hX.1 _)
    have hLaw : P.map V = P.map W := by
      simpa only [V,W,haD] using rogozinStrictStableWholePathScalingV1 P X alpha hX hStable a hdA
    have hMeasure := congrArg (fun m : Measure (NNReal → ℝ) => m (S d)) hLaw
    rw [Measure.map_apply hV (hSm d),Measure.map_apply hW (hSm d)] at hMeasure
    have hET : V ⁻¹' S d =ᵐ[P] A d := by
      filter_upwards [hX.2.2.2.2] with w hw
      apply propext
      change V w ∈ S d ↔ R w ∈ S d
      have hv (s : NNReal) : ContinuousWithinAt (V w) (Ici s) s := by
        apply (hw (a*s)).1.comp (continuous_const.mul continuous_id).continuousWithinAt
        intro u hu
        exact mem_Ici.mpr (mul_le_mul_of_nonneg_left (mem_Ici.mp hu) zero_le)
      rw [hRaw d (V w) hv,hRaw d (R w) (fun t => (hw t).1)]
      constructor
      · rintro ⟨t,ht,h⟩
        exact ⟨a*t,mul_pos hdA ht,h⟩
      · rintro ⟨t,ht,h⟩
        refine ⟨t/a,div_pos ht hdA,?_⟩
        unfold V
        rw [show a*(t/a)=t by field_simp [hdA.ne']]
        exact h
    have hES : W ⁻¹' S d =ᵐ[P] A 1 := by
      filter_upwards [hX.2.2.2.2] with w hw
      apply propext
      change W w ∈ S d ↔ R w ∈ S 1
      have hWR (s : NNReal) : ContinuousWithinAt (W w) (Ici s) s :=
        continuousWithinAt_const.mul (hw s).1
      rw [hRaw d (W w) hWR,hRaw 1 (R w) (fun t => (hw t).1)]
      constructor
      · rintro ⟨t,ht,h⟩
        have h' : d*1 < d*X t w := by simpa only [mul_one] using h
        exact ⟨t,ht,(mul_lt_mul_iff_of_pos_left hd).mp h'⟩
      · rintro ⟨t,ht,h⟩
        have h' : d*1 < d*X t w := (mul_lt_mul_iff_of_pos_left hd).mpr h
        exact ⟨t,ht,by simpa only [mul_one] using h'⟩
    rwa [measure_congr hET,measure_congr hES] at hMeasure
  let g (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have hgp (n : ℕ) : 0 < g n := by unfold g; positivity
  have hga : Antitone g := by
    intro n m h
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_succ h
  have hSmall (v : ℝ) (hv : 0 < v) : ∃ n, g n < v := by
    obtain ⟨n,hn⟩ := exists_nat_gt v⁻¹
    refine ⟨n,?_⟩
    have hn' : v⁻¹ < (n:ℝ)+1 := by linarith
    have hp : 1 < ((n:ℝ)+1)*v := (div_lt_iff₀ hv).1 (by simpa only [one_div,mul_comm] using hn')
    exact (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).2 (by simpa only [mul_comm] using hp)
  have hAmono (a b : ℝ) (hab : a ≤ b) : A b ⊆ A a := by
    intro w hw
    obtain ⟨q,hq,hXq⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨q,hq,hab.trans_lt hXq⟩
  have hMono : Monotone (fun n => A (g n)) := fun _ _ h => hAmono _ _ (hga h)
  have hUnion : A 0 = ⋃ n : ℕ, A (g n) := by
    ext w
    constructor
    · intro hw
      obtain ⟨q,hq,hPos⟩ := mem_iUnion.mp hw
      obtain ⟨n,hn⟩ := hSmall _ hPos
      exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨q,hq,hn⟩⟩
    · intro hw
      obtain ⟨n,hn⟩ := mem_iUnion.mp hw
      exact hAmono _ _ (hgp n).le hn
  rw [hUnion,hMono.measure_iUnion] at h0
  have hConst (n : ℕ) : P (A (g n)) = P (A 1) := haEq _ (hgp _)
  simp only [hConst,iSup_const] at h0
  intro d hd
  exact (measure_congr (hEvents d)).symm.trans ((haEq d hd).trans h0)
