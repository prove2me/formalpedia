-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.gridContactBoundImpliesNegativeIncrementBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:10:18.806351+00:00
-- url     : https://prove2.me/submissions/0f366188-9f6e-4d60-b73e-22377979a2e6

import Theorems.hex_18.hex_7e.Thm_Kyprianou_Ch03_rawRightGermIndepFuturePathV1
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Mathlib.Probability.Independence.Integration
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

def clipMin (R : Real) (x : Nat → Real) : Nat → Real
  | 0 => 0
  | i+1 => min (clipMin R x i) (max (-R-1) (x (i+1)))

theorem clipMin_bounds (R : Real) (hR : 0 ≤ R) (x : Nat → Real) (i : Nat) :
    -R-1 ≤ clipMin R x i ∧ clipMin R x i ≤ 0 := by
  induction i with
  | zero => simp [clipMin]; linarith
  | succ i ih =>
    exact ⟨le_min ih.1 (le_max_left _ _), (min_le_left _ _).trans ih.2⟩

theorem clipMin_contact (R : Real) (x : Nat → Real) (hx0 : x 0 = 0)
    (i : Nat) (hc : ∀ j ≤ i, x i ≤ x j) (hb : -R ≤ x i) :
    clipMin R x i = x i := by
  have hlow (j : Nat) (hj : j ≤ i) : x i ≤ clipMin R x j := by
    induction j with
    | zero => simpa [clipMin,hx0] using hc 0 (Nat.zero_le i)
    | succ j ih =>
      exact le_min (ih (Nat.le_of_succ_le hj)) ((hc (j+1) hj).trans (le_max_right _ _))
  refine le_antisymm ?_ (hlow i le_rfl)
  cases i with
  | zero => simp [clipMin,hx0]
  | succ i =>
    exact (min_le_right _ _).trans (max_le (by linarith) le_rfl)

theorem clipMin_decrease (R : Real) (x : Nat → Real) (hx0 : x 0 = 0)
    (i : Nat) (hc : ∀ j ≤ i, x i ≤ x j) (hb : -R ≤ x i) :
    min 1 (max 0 (-(x (i+1)-x i))) ≤ clipMin R x i - clipMin R x (i+1) := by
  rw [show clipMin R x (i+1) = min (clipMin R x i) (max (-R-1) (x (i+1))) from rfl,
    clipMin_contact R x hx0 i hc hb]
  rcases le_total (x (i+1)) (x i) with h | h
  · rw [max_eq_right (by linarith : 0 ≤ -(x (i+1)-x i))]
    apply le_trans (b := x i - max (-R-1) (x (i+1))) ?_
      (sub_le_sub_left (min_le_right _ _) _)
    rw [le_sub_iff_add_le]
    rw [add_max]
    apply max_le
    · linarith [min_le_left (1 : Real) (-(x (i+1)-x i))]
    · linarith [min_le_right (1 : Real) (-(x (i+1)-x i))]
  · rw [max_eq_left (by linarith : -(x (i+1)-x i) ≤ 0)]
    change min 1 0 ≤ _
    rw [min_eq_right (by norm_num : (0 : Real) ≤ 1)]
    exact sub_nonneg.mpr (min_le_left _ _)

theorem contactMeas {Omega : Type} [m : MeasurableSpace Omega] (x : Nat → Omega → Real)
    (R : Real) (i : Nat) (hm : ∀ j ≤ i, Measurable (x j)) :
    MeasurableSet {w | (∀ j : Nat, j ≤ i → x i w ≤ x j w) ∧ -R ≤ x i w} := by
  have he : {w | (∀ j : Nat, j ≤ i → x i w ≤ x j w) ∧ -R ≤ x i w} =
      (⋂ j : Nat, ⋂ (_ : j ≤ i), {w | x i w ≤ x j w}) ∩ {w | -R ≤ x i w} := by
    ext w; simp
  rw [he]
  exact (MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
    measurableSet_le (hm i le_rfl) (hm j hj)).inter
      (measurableSet_le measurable_const (hm i le_rfl))
theorem solution
    {Omega : Type} [mΩ : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (T : NNReal) (R p : Real) (hT : 0 < T) (hR : 0 ≤ R) (hp : 0 < p)
    (hc : ∀ (h : NNReal) (i : Nat), (i : NNReal) * h ≤ T →
        p ≤ (P {w | (∀ j : Nat, j ≤ i → X ((i : NNReal)*h) w ≤ X ((j : NNReal)*h) w) ∧
          -R ≤ X ((i : NNReal)*h) w}).toReal) :
    ∃ (C : Real) (δ : NNReal), 0 ≤ C ∧ 0 < δ ∧
      ∀ t : NNReal, 0 < t → t < δ →
        (∫ w, min 1 (max 0 (-X t w)) ∂P) ≤ C * (t : Real) := by

  classical
  let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
  have hY := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  have hn := Kyprianou.Ch06.Bridges.genericZeroNormalisation P X hX.2.1
  have hYm (t : NNReal) : Measurable (Y t) := by
    by_cases ht : t = 0
    · simpa [Y,ht] using (measurable_const : Measurable (fun _ : Omega => (0 : Real)))
    · simpa [Y,ht] using hX.1 t
  let D (z : Real) := min 1 (max 0 (-z))
  have hDm : Measurable D := (continuous_const.min
    (continuous_const.max continuous_neg)).measurable
  have hD0 (z : Real) : 0 ≤ D z := by dsimp [D]; positivity
  have hD1 (z : Real) : D z ≤ 1 := min_le_left _ _
  have hDi (f : Omega → Real) (hf : Measurable f) : Integrable (fun w => D (f w)) P :=
    (integrable_const (1 : Real)).mono' (hDm.comp hf).aestronglyMeasurable
      (Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hD0 _)]; exact hD1 _)
  refine ⟨2*(R+1)/(p*(T : Real)),T/2,by positivity,by positivity,?_⟩
  intro t ht htT
  let n : Nat := ⌊(T : Real)/(t : Real)⌋₊
  have htR : 0 < (t : Real) := by exact_mod_cast ht
  have hTR : 0 < (T : Real) := by exact_mod_cast hT
  have hnle : (n : Real)*(t : Real) ≤ (T : Real) :=
    (le_div_iff₀ htR).mp (Nat.floor_le (by positivity))
  have hnlarge : (T : Real) ≤ 2*(n : Real)*(t : Real) := by
    have hh := (div_lt_iff₀ htR).mp (Nat.lt_floor_add_one ((T : Real)/(t : Real)))
    have ht2 : 2*(t : Real) < (T : Real) := by
      have h := NNReal.coe_lt_coe.mpr htT
      push_cast at h
      linarith
    dsimp [n] at *
    nlinarith
  let x (i : Nat) := Y ((i : NNReal)*t)
  let A (i : Nat) : Set Omega := {w | (∀ j : Nat, j ≤ i → x i w ≤ x j w) ∧ -R ≤ x i w}
  let I (i : Nat) : Omega → Real := (A i).indicator (fun _ => 1)
  let V (i : Nat) (w : Omega) := D (x (i+1) w - x i w)
  let M (i : Nat) (w : Omega) := clipMin R (fun j => x j w) i
  have hx (i : Nat) : Measurable (x i) := hYm _
  have hAm (i : Nat) : MeasurableSet (A i) := contactMeas x R i (fun j _ => hx j)
  have hIm (i : Nat) : Measurable (I i) := measurable_const.indicator (hAm i)
  have hVm (i : Nat) : Measurable (V i) := hDm.comp ((hx _).sub (hx _))
  have hM (i : Nat) : Measurable (M i) := by
    induction i with
    | zero => exact measurable_const
    | succ i ih => exact ih.min (measurable_const.max (hx _))
  have hMi (i : Nat) : Integrable (M i) P :=
    (integrable_const (R+1)).mono' (hM i).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs,abs_of_nonpos (clipMin_bounds R hR _ i).2]
        linarith [(clipMin_bounds R hR (fun j => x j w) i).1])
  have hpA (i : Nat) (hi : i ∈ Finset.range n) : p ≤ (P (A i)).toReal := by
    have htime : (i : NNReal)*t ≤ T := by
      apply NNReal.coe_le_coe.mp
      push_cast
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hi))) htR.le).trans hnle
    have hh := hc t i htime
    have he : A i =ᵐ[P] {w | (∀ j : Nat, j ≤ i → X ((i : NNReal)*t) w ≤ X ((j : NNReal)*t) w) ∧ -R ≤ X ((i : NNReal)*t) w} := by
      filter_upwards [hn] with w hw
      apply propext
      change ((∀ j : Nat, j ≤ i → Y ((i : NNReal)*t) w ≤ Y ((j : NNReal)*t) w) ∧ -R ≤ Y ((i : NNReal)*t) w) ↔ ((∀ j : Nat, j ≤ i → X ((i : NNReal)*t) w ≤ X ((j : NNReal)*t) w) ∧ -R ≤ X ((i : NNReal)*t) w)
      simp only [Y,hw]
    rwa [measure_congr he]
  have hstep (i : Nat) : (∫ w, I i w * V i w ∂P) =
      (P (A i)).toReal * (∫ w, D (X t w) ∂P) := by
    let s : NNReal := (i : NNReal)*t
    let Past : MeasurableSpace Omega := ⨅ u : NNReal, ⨅ (_ : s < u), PerfCorrMSQ.natFiltr Y u
    let U : Omega → (NNReal → Real) := fun w r => Y (s+r) w - Y s w
    have hI := @Kyprianou.Ch03.rawRightGermIndepFuturePathV1 Omega mΩ P _ Y hY s
    have hIF : Indep Past (MeasurableSpace.comap U inferInstance) P := hI
    have hAF : MeasurableSet[Past] (A i) := by
      apply MeasurableSpace.measurableSet_iInf.mpr
      intro u
      apply MeasurableSpace.measurableSet_iInf.mpr
      intro hu
      apply @contactMeas Omega (PerfCorrMSQ.natFiltr Y u) x R i
      intro j hj
      have hjt : (j : NNReal)*t ≤ s :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (show 0 ≤ t from bot_le)
      apply measurable_iff_comap_le.mpr
      change MeasurableSpace.comap (x j) _ ≤ _
      change _ ≤ ⨆ v : NNReal, ⨆ (_ : v ≤ u), MeasurableSpace.comap (Y v) inferInstance
      exact le_iSup_of_le ((j : NNReal)*t) (le_iSup_of_le (hjt.trans hu.le) le_rfl)
    have hImF : Measurable[Past] (I i) := measurable_const.indicator hAF
    have htime : (↑(i+1) : NNReal)*t = s+t := by push_cast; dsimp [s]; ring
    have hveq : V i = (fun f : NNReal → Real => D (f t)) ∘ U := by
      funext w
      change D (Y ((↑(i+1):NNReal)*t) w - Y s w) = D (Y (s+t) w - Y s w)
      rw [htime]
    have hVmF : Measurable[MeasurableSpace.comap U inferInstance] (V i) := by
      rw [hveq]
      exact (hDm.comp (measurable_pi_apply t)).comp (measurable_iff_comap_le.mpr le_rfl)
    have hi : IndepFun (I i) (V i) P :=
      (IndepFun_iff_Indep _ _ P).mpr
        (indep_of_indep_of_le_right
          (indep_of_indep_of_le_left hIF (measurable_iff_comap_le.mp hImF))
          (measurable_iff_comap_le.mp hVmF))
    rw [hi.integral_fun_mul_eq_mul_integral (hIm i).aestronglyMeasurable (hVm i).aestronglyMeasurable]
    have hIint : (∫ w, I i w ∂P) = (P (A i)).toReal := by
      dsimp [I]
      rw [integral_indicator (hAm i), integral_const]
      simp [Measure.real]
    have hVint : (∫ w, V i w ∂P) = ∫ w, D (X t w) ∂P := by
      have hstat := hX.2.2.1 s t
      have h1 := integral_map (μ := P) ((hX.1 (s+t)).sub (hX.1 s)).aemeasurable (hDm.aestronglyMeasurable : AEStronglyMeasurable D (@Measure.map Omega Real mΩ _ (fun w => X (s+t) w - X s w) P))
      have h2 := integral_map (μ := P) (hX.1 t).aemeasurable (hDm.aestronglyMeasurable : AEStronglyMeasurable D (@Measure.map Omega Real mΩ _ (X t) P))
      change (∫ y, D y ∂@Measure.map Omega Real mΩ _ (fun w => X (s+t) w - X s w) P) = (∫ w, D (X (s+t) w - X s w) ∂P) at h1
      rw [hstat,h2] at h1
      rw [h1]
      apply integral_congr_ae
      filter_upwards [hn] with w hw
      change D (Y ((↑(i+1):NNReal)*t) w - Y s w) = D (X (s+t) w - X s w)
      simp only [htime,Y,hw]
    rw [hIint,hVint]
  have hbound (i : Nat) (w : Omega) : I i w * V i w ≤ M i w - M (i+1) w := by
    by_cases ha : w ∈ A i
    · simp only [I,indicator_of_mem ha,one_mul]
      exact clipMin_decrease R (fun j => x j w) (by simp [x,Y]) i ha.1 ha.2
    · simp only [I,indicator_of_notMem ha,zero_mul]
      exact sub_nonneg.mpr (min_le_left _ _)
  have hIi (i : Nat) : Integrable (fun w => I i w * V i w) P := by
    apply (integrable_const (1 : Real)).mono' ((hIm i).mul (hVm i)).aestronglyMeasurable
    apply Eventually.of_forall
    intro w
    by_cases ha : w ∈ A i
    · simp [I,indicator_of_mem ha,V,Real.norm_eq_abs,abs_of_nonneg (hD0 _),hD1]
    · simp [I,indicator_of_notMem ha]
  have hsumbound : (∑ i ∈ Finset.range n, ∫ w, I i w * V i w ∂P) ≤ R+1 := by
    rw [← integral_finset_sum _ (fun i _ => hIi i)]
    apply le_trans (integral_mono (integrable_finset_sum _ (fun i _ => hIi i))
      (integrable_const (R+1)) ?_)
    · simp [integral_const, Measure.real]
    · intro w
      calc
        _ ≤ ∑ i ∈ Finset.range n, (M i w - M (i+1) w) :=
          Finset.sum_le_sum (fun i _ => hbound i w)
        _ = M 0 w - M n w := Finset.sum_range_sub' _ _
        _ ≤ R+1 := by
          change 0 - clipMin R (fun j => x j w) n ≤ R+1
          linarith [(clipMin_bounds R hR (fun j => x j w) n).1]
  let a := ∫ w, D (X t w) ∂P
  have ha : 0 ≤ a := integral_nonneg (fun _ => hD0 _)
  have hna : (n : Real)*p*a ≤ R+1 := by
    apply le_trans ?_ hsumbound
    calc
      _ = ∑ i ∈ Finset.range n, p*a := by simp; ring
      _ ≤ _ := Finset.sum_le_sum (fun i hi => by
        rw [hstep i]
        exact mul_le_mul_of_nonneg_right (hpA i hi) ha)
  have hfinal : a ≤ (2*(R+1)/(p*(T : Real)))*(t : Real) := by
    have hineq : a*(p*(T : Real)) ≤ (2*(R+1))*(t : Real) := by
      have h1 := mul_le_mul_of_nonneg_left hnlarge (mul_nonneg ha hp.le)
      have h2 := mul_le_mul_of_nonneg_right hna (by positivity : 0 ≤ 2*(t : Real))
      nlinarith
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (mul_pos hp hTR)).mpr hineq
  exact hfinal
