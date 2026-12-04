-- Prove2me | solution 1 for largeJumpRatioFinitenessBothSignsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:39:11.716157+00:00
-- url     : https://prove2.me/submissions/a3176af6-8720-4c32-af42-d51027da6726

import Theorems.hex_4c.hex_c8.Thm_Kyprianou_Ch07_Bridges_ratioIntegralFiniteUnderBoundedAdditiveDenominator
import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
import Definitions.hex_0e.hex_b8.Def_Kyprianou_Ch07_LevyTailTestsV2
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
open MeasureTheory Filter Set Kyprianou.Ch07
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem truncatedNegativeLargeJumpMoment
    (Pi : Measure Real) (u : Real) (hu : 1 < u) :
    let F := Pi.restrict {z : Real | 1 ≤ |z|}
    iidNegativeTruncatedMean F u = F (Iio 0) + negativeIntegratedTailV2 Pi u := by
  classical
  let C := {z : Real | 1 ≤ |z|}
  let F := Pi.restrict C
  let f (x : Real) := min (max 0 (-x)) u
  have hC : MeasurableSet C := measurableSet_le measurable_const measurable_id.abs
  have hf : Measurable f := (measurable_const.max measurable_id.neg).min measurable_const
  have hfn : ∀ x, 0 ≤ f x := fun _ => le_min (le_max_left _ _) (by linarith)
  change (∫⁻ x, ENNReal.ofReal (f x) ∂ F) = F (Iio 0) + _
  rw [lintegral_eq_lintegral_meas_lt F (Eventually.of_forall hfn) hf.aemeasurable]
  let g (t : Real) := F {x : Real | t < f x}
  change (∫⁻ t in Ioi (0:Real),g t) = F (Iio 0) + _
  let A := Ioo (0:Real) 1
  let B := Ioo (1:Real) u
  let m (t : Real) := (A.indicator (fun _ => F (Iio 0))) t +
    (B.indicator (fun t => Pi (Iio (-t)))) t
  have hneV : ∀ᵐ t : Real ∂ (volume : Measure Real), t ≠ (1:Real) := by
    rw [ae_iff]
    simp
  have hAE : g =ᵐ[volume.restrict (Ioi (0:Real))] m := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi,
      ae_mono (Measure.restrict_le_self (s := Ioi (0:Real))) hneV] with t ht hne
    have ht0 : 0 < t := ht
    rcases lt_or_gt_of_ne hne with ht1 | ht1
    · have he : {x : Real | t < f x} = Iio (-t) := by
        ext x
        change t < min (max 0 (-x)) u ↔ x < -t
        rw [lt_min_iff,lt_max_iff]
        constructor
        · rintro ⟨h | h,_⟩ <;> linarith
        · intro h
          exact ⟨Or.inr (by linarith),ht1.trans hu⟩
      have hEq : Iio (-t) ∩ C = Iio 0 ∩ C := by
        ext x
        constructor
        · rintro ⟨hx,hc⟩
          change x < -t at hx
          exact ⟨show x < 0 by linarith,hc⟩
        · rintro ⟨hx,hc⟩
          show x < -t ∧ x ∈ C
          change x < 0 at hx
          have hc' : 1 ≤ |x| := hc
          rw [abs_of_neg hx] at hc'
          exact ⟨by linarith,hc⟩
      simp [g,m,A,B,ht0,ht1,not_lt_of_ge ht1.le,he, F,Measure.restrict_apply measurableSet_Iio,hEq]
    · by_cases htu : t < u
      · have he : {x : Real | t < f x} = Iio (-t) := by
          ext x
          change t < min (max 0 (-x)) u ↔ x < -t
          rw [lt_min_iff,lt_max_iff]
          constructor
          · rintro ⟨h | h,_⟩ <;> linarith
          · intro h
            exact ⟨Or.inr (by linarith),htu⟩
        have hsub : Iio (-t) ⊆ C := by
          intro x hx
          have hx' : x < -t := hx
          change 1 ≤ |x|
          rw [abs_of_neg (by linarith)]
          linarith
        simp [g,m,A,B,ht0,ht1,not_lt_of_ge ht1.le,htu,he,F,
          Measure.restrict_apply measurableSet_Iio,inter_eq_left.mpr hsub]
      · have he : {x : Real | t < f x} = ∅ := by
          ext x
          simp [f,lt_min_iff,htu]
        simp [g,m,A,B,ht1,not_lt_of_ge ht1.le,htu,he]
  rw [lintegral_congr_ae hAE]
  have hmono : Monotone (fun t : Real => Pi (Iio t)) := fun _ _ h => measure_mono (Iio_subset_Iio h)
  have hm : Measurable (fun t : Real => Pi (Iio (-t))) :=
    hmono.measurable.comp measurable_id.neg
  rw [show m = (fun t => A.indicator (fun _ : Real => F (Iio 0)) t +
      B.indicator (fun t => Pi (Iio (-t))) t) from rfl,
    lintegral_add_left (measurable_const.indicator measurableSet_Ioo) _,
    lintegral_indicator measurableSet_Ioo, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
  have ha : A ∩ Ioi (0:Real) = A := inter_eq_left.mpr fun _ h => h.1
  have hb : B ∩ Ioi (0:Real) = B := inter_eq_left.mpr fun _ h => lt_trans (by norm_num) h.1
  rw [ha,hb,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have hvol : volume A = 1 := by norm_num [A,Real.volume_Ioo]
  rw [hvol,mul_one]
  rfl


private theorem largeJumpPositiveRatioFiniteIff
    (Pi : Measure Real)
    (hM : Pi {z : Real | 1 ≤ |z|} < ⊤)
    (hneg : 0 < Pi (Iio (-2:Real))) :
    let M := Pi.restrict {z : Real | 1 ≤ |z|}
    let F := (M univ)⁻¹ • M
    iidPositiveRatioTest F < ⊤ ↔ negativeDriftTailTestV2 Pi < ⊤ := by
  classical
  let C := {z : Real | 1 ≤ |z|}
  let M := Pi.restrict C
  let q := M univ
  let F := q⁻¹ • M
  let B := Iio (-2:Real)
  let d := Pi B
  let m := iidNegativeTruncatedMean M
  let b := negativeIntegratedTailV2 Pi
  have hC : MeasurableSet C := measurableSet_le measurable_const measurable_id.abs
  have hB : B ⊆ C := fun x hx => by
    have hx' : x < -2 := hx
    change 1 ≤ |x|
    rw [abs_of_neg (show x < 0 by linarith)]
    linarith
  have hMB : M B = d := by
    dsimp [M,d]
    rw [Measure.restrict_apply measurableSet_Iio,inter_eq_left.mpr hB]
  have hqtop : q < ⊤ := by
    dsimp [q,M]
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact hM
  have hdq : d ≤ q := by rw [← hMB]; exact measure_mono (subset_univ _)
  have hq0 : 0 < q := hneg.trans_le hdq
  have hqinv : q⁻¹ ≠ ⊤ := (ENNReal.inv_lt_top.2 hq0).ne
  have hScale : iidPositiveRatioTest F = iidPositiveRatioTest M := by
    have hden (x : Real) : iidNegativeTruncatedMean F x = q⁻¹ * m x := by
      change (∫⁻ z : Real, ENNReal.ofReal (min (max 0 (-z)) x) ∂ (q⁻¹ • M)) =
        q⁻¹ * ∫⁻ z : Real, ENNReal.ofReal (min (max 0 (-z)) x) ∂ M
      rw [lintegral_smul_measure,smul_eq_mul]
    unfold iidPositiveRatioTest
    simp_rw [hden]
    change (∫⁻ x,(ENNReal.ofReal x)/(q⁻¹*m x) ∂ (q⁻¹ • M).restrict (Ioi (0:Real))) =
      ∫⁻ x,(ENNReal.ofReal x)/(m x) ∂ M.restrict (Ioi (0:Real))
    rw [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,← lintegral_const_mul' _ _ hqinv]
    exact lintegral_congr fun x => by
      rw [← mul_div_assoc,ENNReal.mul_div_mul_left _ _ (ENNReal.inv_ne_zero.2 hqtop.ne) hqinv]
  have hdenDiff (x : Real) (hx : 2 < x) : m x = M (Iio 0) + b x :=
    truncatedNegativeLargeJumpMoment Pi x (by linarith)
  have hBounds (x : Real) (hx : 2 < x) : d ≤ b x ∧ b x < ⊤ := by
    have hInf : (∫⁻ _ : Real in Ioo 1 2,d) = d := by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo]
      norm_num
    have hb1 : d ≤ b x := by
      unfold b negativeIntegratedTailV2
      rw [← hInf]
      apply (lintegral_mono_ae (μ := volume.restrict (Ioo (1:Real) 2)) ?_).trans
        (lintegral_mono_set (Ioo_subset_Ioo_right hx.le))
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      exact measure_mono (Iio_subset_Iio (show (-2:Real) ≤ -t by linarith [ht.2]))
    have hb2 : b x ≤ q * volume (Ioo 1 x) := by
      change (∫⁻ t : Real in Ioo 1 x,Pi (Iio (-t))) ≤ q * volume (Ioo 1 x)
      rw [← show (∫⁻ _ : Real in Ioo 1 x,q) = q*volume (Ioo 1 x) by
        rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      have hsub : Iio (-t) ⊆ C := by
        intro z hz
        have hz' : z < -t := hz
        change 1 ≤ |z|
        rw [abs_of_neg (show z < 0 by linarith [ht.1])]
        linarith [ht.1]
      rw [show q = Pi C by
        dsimp [q,M]
        rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]]
      exact measure_mono hsub
    exact ⟨hb1,hb2.trans_lt (ENNReal.mul_lt_top hqtop (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))⟩
  let R (x : Real) := ENNReal.ofReal x / m x
  have hsmall : (∫⁻ x in Ioc (0:Real) 2,R x ∂ M) < ⊤ := by
    let k := (2:ENNReal)/d
    have hk : k < ⊤ := ENNReal.div_lt_top (by norm_num) hneg.ne'
    have hUpper : ∀ᵐ x ∂ M.restrict (Ioc (0:Real) 2), R x ≤ k := by
      filter_upwards [ae_restrict_mem (μ := M) measurableSet_Ioc] with x hx
      have hx0 : 0 < x := hx.1
      have hx2 : x ≤ 2 := hx.2
      have hl : ENNReal.ofReal x * d ≤ m x := by
        have HH : ∀ z ∈ B, ENNReal.ofReal x ≤ ENNReal.ofReal (min (max 0 (-z)) x) := by
          intro z hz
          have hz' : z < -2 := hz
          rw [min_eq_right (le_max_right _ _ |>.trans' (show x ≤ -z by linarith))]
        calc
          ENNReal.ofReal x * d = ∫⁻ _ : Real in B, ENNReal.ofReal x ∂ M := by
            rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,hMB]
          _ ≤ ∫⁻ z in B, ENNReal.ofReal (min (max 0 (-z)) x) ∂ M :=
            lintegral_mono_ae ((ae_restrict_mem (μ := M) measurableSet_Iio).mono HH)
          _ ≤ m x := lintegral_mono' Measure.restrict_le_self le_rfl
      have hX : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.2 hx0).ne'
      have hdiv : ENNReal.ofReal x / (ENNReal.ofReal x*d) = (1:ENNReal)/d :=
        by simpa only [mul_one] using (ENNReal.mul_div_mul_left 1 d hX ENNReal.ofReal_ne_top)
      exact (ENNReal.div_le_div_left hl _).trans (hdiv.trans_le (by exact ENNReal.div_le_div_right (by norm_num) _))
    calc
      _ ≤ ∫⁻ _ : Real in Ioc (0:Real) 2,k ∂ M := lintegral_mono_ae hUpper
      _ = k * M (Ioc (0:Real) 2) := by
        rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
      _ < ⊤ := ENNReal.mul_lt_top hk (lt_of_le_of_lt (measure_mono (subset_univ _)) hqtop)
  have hdomain : Ioi (0:Real) = Ioc 0 2 ∪ Ioi 2 := by
    ext x
    simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor <;> intro h
    · by_cases h' : x ≤ 2
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr (lt_of_not_ge h')
    · rcases h with h|h
      · exact h.1
      · linarith
  have hdisj : Disjoint (Ioc (0:Real) 2) (Ioi 2) := by
    rw [disjoint_left]
    exact fun _ hx hy => not_lt_of_ge hx.2 hy
  have hRlarge : M.restrict (Ioi (2:Real)) = Pi.restrict (Ioi 2) := by
    dsimp [M]
    rw [Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr]
    intro z hz
    have hz' : (2:Real) < z := hz
    change 1 ≤ |z|
    rw [abs_of_pos (show 0<z by linarith)]
    linarith
  change iidPositiveRatioTest F < ⊤ ↔ _
  rw [hScale]
  change (∫⁻ x in Ioi (0:Real),R x ∂ M) < ⊤ ↔ _
  rw [hdomain,lintegral_union measurableSet_Ioi hdisj,ENNReal.add_lt_top]
  simp only [hsmall,true_and,hRlarge]
  have hInt : (∫⁻ x in Ioi (2:Real),R x ∂ Pi) =
      ∫⁻ x in Ioi (2:Real), ENNReal.ofReal x / (M (Iio 0) + b x) ∂ Pi := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := Pi) measurableSet_Ioi] with x hx
    change ENNReal.ofReal x / m x = _
    rw [hdenDiff x hx]
  rw [hInt]
  exact (Kyprianou.Ch07.Bridges.ratioIntegralFiniteUnderBoundedAdditiveDenominator
    (Pi.restrict (Ioi 2)) ENNReal.ofReal b (M (Iio 0)) d
    (lt_of_le_of_lt (measure_mono (subset_univ _)) hqtop) hneg (hdq.trans_lt hqtop)
    ((ae_restrict_mem (μ := Pi) measurableSet_Ioi).mono hBounds)).symm

private theorem largeJumpTwoSidedTailPositiveOfUndefined
    (Pi : Measure Real) (hM : Pi {z : Real | 1 ≤ |z|} < ⊤)
    (hU : HasUndefinedIIDMarkMean (((Pi.restrict {z : Real | 1 ≤ |z|}) univ)⁻¹ •
      Pi.restrict {z : Real | 1 ≤ |z|})) :
    0 < Pi (Ioi (2:Real)) ∧ 0 < Pi (Iio (-2:Real)) := by
  let C := {z : Real | 1 ≤ |z|}
  let M := Pi.restrict C
  let q := M univ
  let F := q⁻¹ • M
  have hq : q < ⊤ := by
    dsimp [q,M]
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact hM
  have hq0 : q ≠ 0 := by
    intro hz
    have hm0 : M = 0 := Measure.measure_univ_eq_zero.mp hz
    have hF0 : F = 0 := by simp [F,hm0]
    have hp : (∫⁻ x : Real,ENNReal.ofReal x ∂ F)=⊤ := hU.1
    rw [hF0,lintegral_zero_measure] at hp
    exact (by norm_num : (0:ENNReal) ≠ ⊤) hp
  have hFu : F univ < ⊤ := by
    dsimp [F]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (bot_lt_iff_ne_bot.mpr hq0)) hq
  constructor
  · by_contra! h
    have hzero : Pi (Ioi (2:Real)) = 0 := le_antisymm h bot_le
    have hFzero : F (Ioi (2:Real)) = 0 := by
      have hMzero : M (Ioi (2:Real)) = 0 :=
        le_antisymm (hzero ▸ Measure.restrict_le_self (s := C) (Ioi (2:Real))) bot_le
      simp [F,Measure.smul_apply,hMzero]
    have hbound : ∀ᵐ x ∂ F, x ≤ (2:Real) := by
      rw [ae_iff]
      change F {x : Real | ¬ x ≤ 2} = 0
      have he : {x : Real | ¬ x ≤ 2} = Ioi 2 := by ext x; simp
      rw [he]
      exact hFzero
    have hp : (∫⁻ x : Real,ENNReal.ofReal x ∂ F)=⊤ := hU.1
    have hh : (∫⁻ x : Real,ENNReal.ofReal x ∂ F) < ⊤ := by
      calc
        _ ≤ ∫⁻ _ : Real,(2:ENNReal) ∂ F := lintegral_mono_ae
          (hbound.mono fun _ h => by simpa using ENNReal.ofReal_le_ofReal h)
        _ < ⊤ := by rw [lintegral_const]; exact ENNReal.mul_lt_top (by norm_num) hFu
    exact hh.ne hp
  · by_contra! h
    have hzero : Pi (Iio (-2:Real)) = 0 := le_antisymm h bot_le
    have hFzero : F (Iio (-2:Real)) = 0 := by
      have hMzero : M (Iio (-2:Real)) = 0 :=
        le_antisymm (hzero ▸ Measure.restrict_le_self (s := C) (Iio (-2:Real))) bot_le
      simp [F,Measure.smul_apply,hMzero]
    have hbound : ∀ᵐ x ∂ F, (-2:Real) ≤ x := by
      rw [ae_iff]
      change F {x : Real | ¬ -2 ≤ x} = 0
      have he : {x : Real | ¬ -2 ≤ x} = Iio (-2) := by ext x; simp
      rw [he]
      exact hFzero
    have hp : (∫⁻ x : Real,ENNReal.ofReal (-x) ∂ F)=⊤ := hU.2
    have hh : (∫⁻ x : Real,ENNReal.ofReal (-x) ∂ F) < ⊤ := by
      calc
        _ ≤ ∫⁻ _ : Real,(2:ENNReal) ∂ F := lintegral_mono_ae
          (hbound.mono fun x h => by
            have h' : -x ≤ (2:Real) := by linarith
            simpa using ENNReal.ofReal_le_ofReal h')
        _ < ⊤ := by rw [lintegral_const]; exact ENNReal.mul_lt_top (by norm_num) hFu
    exact hh.ne hp

open MeasureTheory Set Kyprianou.Ch07
open scoped ENNReal
set_option autoImplicit false

private theorem negativeDriftTailTestReflectsToPositiveV2 (Pi : Measure Real) :
    negativeDriftTailTestV2 (Pi.map (fun x : Real => -x)) = positiveDriftTailTestV2 Pi := by
  let f := fun x : Real => -x
  have hf : Measurable f := measurable_id.neg
  have hSet (y : Real) : (Pi.map f) (Iio (-y)) = Pi (Ioi y) := by
    rw [Measure.map_apply hf measurableSet_Iio]
    congr 1
    ext x
    change -x < -y ↔ y < x
    exact neg_lt_neg_iff
  have hTail (x : Real) : negativeIntegratedTailV2 (Pi.map f) x = positiveIntegratedTailV2 Pi x := by
    unfold negativeIntegratedTailV2 positiveIntegratedTailV2
    simp_rw [hSet]
  have hMon : Monotone (positiveIntegratedTailV2 Pi) := by
    intro x y h
    exact lintegral_mono_set (Ioo_subset_Ioo_right h)
  have hMeas : Measurable (fun x : Real => ENNReal.ofReal x / positiveIntegratedTailV2 Pi x) :=
    ENNReal.measurable_ofReal.div hMon.measurable
  change negativeDriftTailTestV2 (Pi.map f) = _
  unfold negativeDriftTailTestV2 positiveDriftTailTestV2
  simp_rw [hTail]
  rw [← lintegral_indicator measurableSet_Ioi,← lintegral_indicator measurableSet_Iio,
    lintegral_map (hMeas.indicator measurableSet_Ioi) hf]
  apply lintegral_congr
  intro x
  by_cases hx : x < -2
  · have hfx : f x ∈ Ioi (2:Real) := by change 2 < -x; linarith
    have habs : |x| = -x := abs_of_neg (by linarith)
    simp [hfx,hx,habs,f]
  · have hfx : f x ∉ Ioi (2:Real) := by change ¬ 2 < -x; push_neg at hx; linarith
    have hx' : x ∉ Iio (-2:Real) := hx
    rw [Set.indicator_of_notMem hfx,Set.indicator_of_notMem hx']

theorem solution
    (Pi : Measure Real) (hM : Pi {z : Real | 1 ≤ |z|} < ⊤)
    (hU : HasUndefinedIIDMarkMean (((Pi.restrict {z : Real | 1 ≤ |z|}) univ)⁻¹ •
      Pi.restrict {z : Real | 1 ≤ |z|})) :
    let M := Pi.restrict {z : Real | 1 ≤ |z|}
    let F := (M univ)⁻¹ • M
    (iidPositiveRatioTest F < ⊤ ↔ negativeDriftTailTestV2 Pi < ⊤) ∧
    (iidNegativeRatioTest F < ⊤ ↔ positiveDriftTailTestV2 Pi < ⊤) := by
  let C := {z : Real | 1 ≤ |z|}
  let M := Pi.restrict C
  let F := (M univ)⁻¹ • M
  let f := fun x : Real => -x
  let Pi' := Pi.map f
  let M' := Pi'.restrict C
  have hf : Measurable f := measurable_id.neg
  have hC : MeasurableSet C := measurableSet_le measurable_const measurable_id.abs
  have hpre : f ⁻¹' C = C := by ext z; simp [C,f]
  have hM' : Pi' C < ⊤ := by
    dsimp [Pi']
    rwa [Measure.map_apply hf hC,hpre]
  have hMM : M' = M.map f := by
    ext B hB
    change Pi'.restrict C B = (Pi.restrict C).map f B
    rw [Measure.restrict_apply hB,show Pi' = Pi.map f from rfl,Measure.map_apply hf (hB.inter hC),
      Measure.map_apply hf hB, Measure.restrict_apply (hf hB),Set.preimage_inter,hpre]
  have hMass : M' univ = M univ := by rw [hMM,Measure.map_apply hf MeasurableSet.univ,preimage_univ]
  obtain ⟨hpos,hneg⟩ := largeJumpTwoSidedTailPositiveOfUndefined Pi hM hU
  have hneg' : 0 < Pi' (Iio (-2:Real)) := by
    dsimp [Pi']
    rw [Measure.map_apply hf measurableSet_Iio]
    have he : f ⁻¹' Iio (-2:Real) = Ioi 2 := by
      ext z
      change -z < -2 ↔ 2 < z
      exact neg_lt_neg_iff
    rwa [he]
  have hF' : (M' univ)⁻¹ • M' = F.map f := by
    dsimp [F]
    rw [hMass,hMM,Measure.map_smul]
  have he := largeJumpPositiveRatioFiniteIff Pi' hM' hneg'
  change iidPositiveRatioTest ((M' univ)⁻¹ • M') < ⊤ ↔ negativeDriftTailTestV2 Pi' < ⊤ at he
  rw [hF', show negativeDriftTailTestV2 Pi' = positiveDriftTailTestV2 Pi from
    negativeDriftTailTestReflectsToPositiveV2 Pi] at he
  exact ⟨largeJumpPositiveRatioFiniteIff Pi hM hneg,he⟩

