-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.openRegularityZeroOppositeExtremumOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:26:45.505916+00:00
-- url     : https://prove2.me/submissions/2b779a69-15a2-4507-8eab-2290b0afafba

import Theorems.hex_79.hex_21.Thm_Kyprianou_Ch03_supInfCadlagDyadicExtremaLimitsV1
import Theorems.hex_bf.hex_2d.Thm_Kyprianou_Ch03_supInfDuality_of_dyadicPairLaws
import Theorems.hex_29.hex_8d.Thm_Kyprianou_Ch03_supInfDuality_dyadicPairLaw
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_49.hex_bf.Thm_Kyprianou_Ch04_levyJointMeasurableVersionV1
import Theorems.hex_e2.hex_97.Thm_Kyprianou_Ch06_cadlagFromPathRegularity
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Filter ProbabilityTheory Set Topology Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Immediate entrance is equivalent to arbitrarily early strictly positive hits. -/
theorem entrance_zero_iff_early {Omega : Type} (X : NNReal → Omega → Real)
    (w : Omega) (B : Set Real) :
    firstEntranceTime X 0 B w = 0 ↔
      ∀ r : NNReal, 0 < r → ∃ t : NNReal, 0 < t ∧ t < r ∧ X t w ∈ B := by
  constructor
  · intro hz r hr
    by_contra! h
    have hl : (r : WithTop NNReal) ≤ firstEntranceTime X 0 B w := by
      apply le_sInf
      rintro _ ⟨t, ⟨ht, hB⟩, rfl⟩
      apply WithTop.coe_le_coe.mpr
      by_contra! ht'
      exact h t ht ht' (by simpa only [zero_add] using hB)
    rw [hz] at hl
    exact (not_le_of_gt hr) (WithTop.coe_le_coe.mp hl)
  · intro h
    apply le_antisymm
    · by_contra! hb
      obtain ⟨v, hv, hvq⟩ := exists_between hb
      have hvt : v ≠ ⊤ := ne_of_lt (hvq.trans_le le_top)
      obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp hvt
      have hr : 0 < r := WithTop.coe_lt_coe.mp hv
      obtain ⟨t, ht, htr, hB⟩ := h r hr
      have hle : firstEntranceTime X 0 B w ≤ (t : WithTop NNReal) :=
        sInf_le ⟨t, ⟨ht, by simpa only [zero_add] using hB⟩, rfl⟩
      exact (not_le_of_gt (WithTop.coe_lt_coe.mpr htr |>.trans hvq)) hle
    · exact bot_le


/-- Measurable time-path proxies for the two running extrema. -/
theorem extrema_proxies {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) :
    ∃ A B V : NNReal × Omega → Real,
      Measurable A ∧ Measurable B ∧ Measurable V ∧
      ∀ᵐ w ∂P, ∀ t : NNReal, 0 < t →
        A (t,w) = runningMaximum X t w ∧
        B (t,w) = sInf ((fun u : NNReal => X u w) '' Icc 0 t) ∧
        V (t,w) = X t w := by
  let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
  have hY := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  obtain ⟨Z,hZm,hZe⟩ := Kyprianou.Ch04.levyJointMeasurableVersionV1 P Y hY
  let F (n : Nat) (i : Fin (2^n+1)) (z : NNReal × Omega) :=
    Z ((i.val : NNReal) * (z.1 / ((2^n : Nat) : NNReal))) z.2
  have hF (n : Nat) (i : Fin (2^n+1)) : Measurable (F n i) :=
    hZm.comp (show Measurable (fun z : NNReal × Omega =>
      ((i.val : NNReal) * (z.1 / ((2^n : Nat) : NNReal)), z.2)) by fun_prop)
  let A (z : NNReal × Omega) := limsup (fun n => sSup (range (fun i => F n i z))) atTop
  let B (z : NNReal × Omega) := liminf (fun n => sInf (range (fun i => F n i z))) atTop
  refine ⟨A,B,fun z => Z z.1 z.2,Measurable.limsup (fun n => Measurable.iSup (hF n)),
    Measurable.liminf (fun n => Measurable.iInf (hF n)),hZm,?_⟩
  have hc := Kyprianou.Ch06.cadlagFromPathRegularity P X hX.2.2.2.2
  have hn := Kyprianou.Ch06.Bridges.genericZeroNormalisation P X hX.2.1
  filter_upwards [hZe,hc,hn] with w hw hc hwN
  have hZX (t : NNReal) : Z t w = X t w := (hw t).trans (hwN t)
  intro t ht
  have hlim := Kyprianou.Ch03.supInfCadlagDyadicExtremaLimitsV1 (fun u => X u w) hc t ht
  refine ⟨?_,?_,hZX t⟩
  · simpa [A,F,hZX,runningMaximum,LevyExtrema.SBA.runSup] using hlim.1.limsup_eq
  · simpa [B,F,hZX] using hlim.2.liminf_eq

/-- Full outer probability of an event disjoint almost surely from a measurable set forces nullity. -/
theorem null_of_disjoint_full {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (E N : Set Omega)
    (hE : P E = 1) (hN : MeasurableSet N)
    (hdisj : E ≤ᵐ[P] Nᶜ) : P N = 0 := by
  have hle := measure_mono_ae hdisj
  rw [hE] at hle
  have hfull : P Nᶜ = 1 := le_antisymm (by
    simpa only [measure_univ] using measure_mono (μ := P) (Set.subset_univ Nᶜ)) hle
  have h := measure_compl (μ := P) hN.compl (measure_ne_top P Nᶜ)
  simpa [hfull] using h

/-- Fixed positive time has zero minimum-contact probability under positive regularity. -/
theorem fixed_min_contact_null {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) (hr : IsRegularFor P X 0 (Ioi 0))
    (A B V : NNReal × Omega → Real) (hA : Measurable A) (hB : Measurable B)
    (hV : Measurable V)
    (he : ∀ᵐ w ∂P, ∀ t : NNReal, 0 < t →
      A (t,w) = runningMaximum X t w ∧
      B (t,w) = sInf ((fun u : NNReal => X u w) '' Icc 0 t) ∧ V (t,w) = X t w)
    (t : NNReal) (ht : 0 < t) :
    P {w | V (t,w) = B (t,w)} = 0 := by
  let N : Set Omega := {w | A (t,w) = 0}
  have hAt : Measurable (fun w => A (t,w)) := hA.comp (measurable_const.prodMk measurable_id)
  have hBt : Measurable (fun w => B (t,w)) := hB.comp (measurable_const.prodMk measurable_id)
  have hVt : Measurable (fun w => V (t,w)) := hV.comp (measurable_const.prodMk measurable_id)
  have hN : MeasurableSet N := measurableSet_eq_fun hAt measurable_const
  have hc := Kyprianou.Ch06.cadlagFromPathRegularity P X hX.2.2.2.2
  have hnull : P N = 0 := by
    apply null_of_disjoint_full P {w | firstEntranceTime X 0 (Ioi 0) w = 0} N hr hN
    filter_upwards [he,hc] with w hw hcw
    intro hhit hzero
    obtain ⟨u,hu,hut,hpos⟩ := (entrance_zero_iff_early X w (Ioi 0)).mp hhit t ht
    have hbd := Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun u => X u w) hcw 1 t
    have hbd' : BddAbove ((fun u => X u w) '' Icc 0 t) := by simpa using hbd
    have hle : X u w ≤ runningMaximum X t w :=
      le_csSup hbd' ⟨u,⟨bot_le,hut.le⟩,rfl⟩
    rw [← (hw t ht).1] at hle
    exact (not_le_of_gt hpos) (by simpa [N] using hle.trans_eq hzero)
  let Y : NNReal → Omega → Real := fun u w => if u = 0 then 0 else X u w
  have hY := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  have hn := Kyprianou.Ch06.Bridges.genericZeroNormalisation P X hX.2.1
  have hLaw := Kyprianou.Ch03.supInfDuality_of_dyadicPairLaws P Y hY t ht
    (fun n => Kyprianou.Ch03.supInfDuality_dyadicPairLaw P Y hY t ht n)
  let f : Omega → Real × Real := fun w => (A (t,w), A (t,w) - V (t,w))
  let g : Omega → Real × Real := fun w => (V (t,w) - B (t,w), -B (t,w))
  have hf : Measurable f := hAt.prodMk (hAt.sub hVt)
  have hg : Measurable g := (hVt.sub hBt).prodMk hBt.neg
  have hfe : f =ᵐ[P] (fun w =>
      let a := LevyExtrema.SBA.runSup (fun u => Y u w) t
      (a,a-Y t w)) := by
    filter_upwards [he,hn] with w hw hNw
    have hpath : (fun u => Y u w) = fun u => X u w := funext hNw
    obtain ⟨ha,hb,hv⟩ := hw t ht
    have hYt : Y t w = X t w := hNw t
    simp [f, hpath, hYt, ha, hv, runningMaximum, LevyExtrema.SBA.runSup]
  have hge : g =ᵐ[P] (fun w =>
      let b := sInf ((fun u : NNReal => Y u w) '' Icc 0 t)
      (Y t w-b,-b)) := by
    filter_upwards [he,hn] with w hw hNw
    have hpath : (fun u => Y u w) = fun u => X u w := funext hNw
    obtain ⟨ha,hb,hv⟩ := hw t ht
    have hYt : Y t w = X t w := hNw t
    simp [g,hpath,hYt,hb,hv]
  have hfg : P.map f = P.map g := (Measure.map_congr hfe).trans
    (hLaw.trans (Measure.map_congr hge).symm)
  let S : Set (Real × Real) := {z | z.1 = 0}
  have hS : MeasurableSet S := measurableSet_eq_fun measurable_fst measurable_const
  have h := congrArg (fun m : Measure (Real × Real) => m S) hfg
  rw [Measure.map_apply hf hS,Measure.map_apply hg hS] at h
  have hpre : g ⁻¹' S = {w | V (t,w) = B (t,w)} := by
    ext w
    simp [g,S,sub_eq_zero]
  rw [hpre] at h
  exact h.symm.trans hnull

/-- Tonelli transfers the fixed positive-time nullity to the source occupation integral. -/
theorem min_occupation_zero {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) (hr : IsRegularFor P X 0 (Ioi 0)) :
    ∀ᵐ w ∂P, (∫⁻ t : NNReal, if X t w = sInf ((fun u : NNReal => X u w) '' Icc 0 t)
      then (1 : ENNReal) else 0 ∂(Measure.map Real.toNNReal
        (volume.restrict (Ici (0 : Real))))) = 0 := by
  obtain ⟨A,B,V,hA,hB,hV,he⟩ := extrema_proxies P X hX
  let μ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))
  have hpos : ∀ᵐ t ∂μ, 0 < t := by
    apply (ae_map_iff measurable_real_toNNReal.aemeasurable measurableSet_Ioi).mpr
    have ha : ∀ᵐ x ∂volume.restrict (Ici (0 : Real)), 0 < x := by
      rw [ae_iff]
      have hset : {x : Real | ¬ 0 < x} ∩ Ici (0 : Real) = {0} := by
        ext x
        simp only [mem_inter_iff,mem_ofPred_eq,mem_Ici,mem_singleton_iff,not_lt]
        exact ⟨fun h => le_antisymm h.1 h.2,fun h => h ▸ ⟨le_rfl,le_rfl⟩⟩
      have hm : MeasurableSet {x : Real | ¬ 0 < x} := measurableSet_Ioi.compl
      rw [Measure.restrict_apply hm, hset, Real.volume_singleton]
    filter_upwards [ha] with x hx
    exact Real.toNNReal_pos.mpr hx
  let F : NNReal × Omega → ENNReal := fun z => if V z = B z then 1 else 0
  have hF : Measurable F := Measurable.ite (measurableSet_eq_fun hV hB)
    measurable_const measurable_const
  have hzero : ∀ᵐ t ∂μ, (∫⁻ w, F (t,w) ∂P) = 0 := by
    filter_upwards [hpos] with t ht
    have hf := fixed_min_contact_null P X hX hr A B V hA hB hV he t ht
    have hAe : ∀ᵐ w ∂P, V (t,w) ≠ B (t,w) := by
      rw [ae_iff]
      simpa only [not_not] using hf
    calc
      _ = ∫⁻ w : Omega, (0 : ENNReal) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [hAe] with w hw
        simp [F,hw]
      _ = 0 := lintegral_zero
  have hInt : (∫⁻ z, F z ∂μ.prod P) = 0 := by
    rw [lintegral_prod F hF.aemeasurable]
    calc
      _ = ∫⁻ t : NNReal, (0 : ENNReal) ∂μ := lintegral_congr_ae hzero
      _ = 0 := lintegral_zero
  have hInt' : (∫⁻ w, ∫⁻ t, F (t,w) ∂μ ∂P) = 0 := by
    rw [← lintegral_prod_symm F hF.aemeasurable]
    exact hInt
  have hMeas : Measurable (fun w => ∫⁻ t, F (t,w) ∂μ) :=
    Measurable.lintegral_prod_right (f := fun w t => F (t,w))
      (hF.comp measurable_swap)
  have hAE := (lintegral_eq_zero_iff hMeas).mp hInt'
  filter_upwards [he,hAE] with w hw hz
  change (∫⁻ t, _ ∂μ) = 0
  change (∫⁻ t, F (t,w) ∂μ) = 0 at hz
  refine Eq.trans ?_ hz
  apply lintegral_congr_ae
  filter_upwards [hpos] with t ht
  obtain ⟨ha,hb,hv⟩ := hw t ht
  simp [F,hb,hv]

/-- Reflection gives the maximum-contact counterpart. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) :
    (IsRegularFor P X 0 (Ioi 0) →
      ∀ᵐ w ∂P, (∫⁻ t : NNReal, if X t w =
        sInf ((fun u : NNReal => X u w) '' Icc 0 t) then (1 : ENNReal) else 0
        ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))) = 0) ∧
    (IsRegularFor P X 0 (Iio 0) →
      ∀ᵐ w ∂P, (∫⁻ t : NNReal, if X t w = runningMaximum X t w then (1 : ENNReal) else 0
        ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))) = 0) := by
  refine ⟨min_occupation_zero P X hX, ?_⟩
  intro hr
  let Z : NNReal → Omega → Real := fun t w => -X t w
  have hZ := Kyprianou.Ch07.realLevyProcessNegation P X hX
  have heq (w : Omega) : firstEntranceTime Z 0 (Ioi 0) w =
      firstEntranceTime X 0 (Iio 0) w := by
    unfold firstEntranceTime
    congr 2
    ext t
    simp [Z]
  have hreg : IsRegularFor P Z 0 (Ioi 0) := by
    unfold IsRegularFor at hr ⊢
    simpa only [heq] using hr
  have hz := min_occupation_zero P Z hZ hreg
  filter_upwards [hz] with w hw
  refine Eq.trans ?_ hw
  apply lintegral_congr
  intro t
  have hs : ((fun u => Z u w) '' Icc 0 t) =
      Neg.neg '' ((fun u => X u w) '' Icc 0 t) := by
    rw [Set.image_image]
  rw [hs]
  simp [Z,runningMaximum]
  rfl
