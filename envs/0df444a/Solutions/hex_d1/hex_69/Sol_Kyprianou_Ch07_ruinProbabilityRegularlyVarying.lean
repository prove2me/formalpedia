-- Prove2me | solution 1 for Kyprianou.Ch07.ruinProbabilityRegularlyVarying
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:10:54.154252+00:00
-- url     : https://prove2.me/submissions/f1ae3dc4-ac47-4719-b333-8febd8550952

import Theorems.hex_44.hex_6c.Thm_Kyprianou_Ch07_ruinIntegratedTailAsymptotic
import Theorems.hex_8e.hex_8d.Thm_Kyprianou_Ch07_regularlyVaryingAtInfinity_of_tendsto_ratio_one
import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false

private theorem monotoneRegularVariationDyadicMajorantV1
    (f : Real → Real) (rho p : Real) (hrp : rho < p) (hp : p < 0)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity f rho)
    (hMon : ∀ x y : Real, 0 < x → x ≤ y → f y ≤ f x) :
    ∃ T : Real, 0 < T ∧ ∀ x : Real, T ≤ x → ∀ y : Real, 1 < y →
      f (x*y) / f x ≤ ((2:Real)^p)⁻¹ * y^p := by
  classical
  obtain ⟨hpos,hscale⟩ := hR
  let c : Real := (2:Real)^p
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hρc : (2:Real)^rho < c := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hrp
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp ((hscale 2 (by norm_num)).eventually (Iio_mem_nhds hρc))
  let T := max T₀ 1
  have hT : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨T,hT,?_⟩
  intro x hx y hy
  have hxpos : 0 < x := hT.trans_le hx
  have hstep (z : Real) (hz : T ≤ z) : f (2*z) ≤ c * f z :=
    ((div_lt_iff₀ (hpos z (hT.trans_le hz))).mp (hT₀ z ((le_max_left _ _).trans hz))).le
  have hbound (n : Nat) : f (x*(2:Real)^n) ≤ c^n * f x := by
    induction n with
    | zero => simp
    | succ n ih =>
        have he : x*(2:Real)^(n+1) = 2*(x*(2:Real)^n) := by rw [pow_succ]; ring
        have hh : x ≤ x*(2:Real)^n :=
          le_mul_of_one_le_right hxpos.le (one_le_pow₀ (by norm_num))
        rw [he]
        calc
          f (2*(x*(2:Real)^n)) ≤ c * f (x*(2:Real)^n) := hstep _ (hx.trans hh)
          _ ≤ c * (c^n*f x) := mul_le_mul_of_nonneg_left ih hc.le
          _ = c^(n+1)*f x := by rw [pow_succ]; ring
  have hex : ∃ n : Nat, y ≤ (2:Real)^n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt y (show (1:Real)<2 by norm_num)
    exact ⟨n,hn.le⟩
  let n := Nat.find hex
  have hn : y ≤ (2:Real)^n := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h; rw [h,pow_zero] at hn; exact (not_le_of_gt hy) hn
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hip : (2:Real)^i < y := by
    apply lt_of_not_ge
    apply Nat.find_min hex
    change i < n
    rw [hi]; omega
  have hc_pow (j : Nat) : c^j = ((2:Real)^j)^p := by
    calc
      c^j = (2:Real)^(p * (j:Real)) := by
        rw [Real.rpow_mul (by norm_num : (0:Real)≤2),Real.rpow_natCast]
      _ = (2:Real)^((j:Real) * p) := by rw [mul_comm p]
      _ = ((2:Real)^j)^p := by
        rw [Real.rpow_mul (by norm_num : (0:Real)≤2),Real.rpow_natCast]
  have hcy : c^(i+1) ≤ y^p := by
    rw [hi] at hn
    rw [hc_pow]
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hy) hn hp.le
  calc
    f (x*y)/f x ≤ f (x*(2:Real)^i)/f x :=
      div_le_div_of_nonneg_right (hMon _ _ (by positivity) (mul_le_mul_of_nonneg_left hip.le hxpos.le)) (hpos _ hxpos).le
    _ ≤ c^i := (div_le_iff₀ (hpos _ hxpos)).mpr (hbound i)
    _ ≤ c⁻¹ * y^p := by
      apply (le_inv_mul_iff₀ hc).mpr
      rw [mul_comm c,← pow_succ]
      exact hcy

private theorem monotoneRegularVariationIntegratedTailV1
    (f : Real → Real) (rho : Real) (hrho : rho < -1)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity f rho)
    (hMon : ∀ x y : Real, 0 < x → x ≤ y → f y ≤ f x)
    (hMeas : Measurable f) :
    (Tendsto (fun x : Real => (∫ y in Ioi x, f y) / (x * f x)) atTop
      (nhds (-1 / (rho + 1)))) ∧
    Kyprianou.Ch05.RegularlyVaryingAtInfinity (fun x : Real => ∫ y in Ioi x, f y) (rho + 1) := by
  classical
  let p : Real := (rho - 1)/2
  have hp1 : p < -1 := by dsimp [p]; linarith
  obtain ⟨T,hT,hbd⟩ := monotoneRegularVariationDyadicMajorantV1 f rho p
    (by dsimp [p]; linarith) (by linarith) hR hMon
  have hInt (x : Real) (hx : 0 < x) : IntegrableOn f (Ioi x) := by
    let c : Real := ((2:Real)^p)⁻¹
    let A : Real := f x / T^p
    let B : Real := c * f T * (T⁻¹)^p
    have hAp : 0 ≤ A := div_nonneg (hR.1 _ hx).le (Real.rpow_nonneg hT.le _)
    have hBp : 0 ≤ B := mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _))
      (hR.1 _ hT).le) (Real.rpow_nonneg (inv_nonneg.mpr hT.le) _)
    apply ((integrableOn_Ioi_rpow_of_lt hp1 hx).const_mul (A+B)).mono' hMeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hxy : x < y := hy
    have hyp := hx.trans hxy
    rw [Real.norm_eq_abs,abs_of_pos (hR.1 y hyp)]
    have hypow : 0 ≤ y^p := Real.rpow_nonneg hyp.le _
    by_cases hyT : y ≤ T
    · have h := Real.rpow_le_rpow_of_nonpos hyp hyT (by linarith : p ≤ 0)
      calc
        f y ≤ f x := hMon x y hx hxy.le
        _ = A * T^p := by dsimp [A]; field_simp [(Real.rpow_pos_of_pos hT p).ne']
        _ ≤ A * y^p := mul_le_mul_of_nonneg_left h hAp
        _ ≤ (A+B)*y^p := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hBp) hypow
    · have hz : 1 < y / T := (lt_div_iff₀ hT).mpr (by simpa using lt_of_not_ge hyT)
      have hh := hbd T le_rfl (y/T) hz
      rw [show T*(y/T) = y by field_simp [hT.ne']] at hh
      have h' := (div_le_iff₀ (hR.1 _ hT)).mp hh
      rw [div_eq_mul_inv,Real.mul_rpow hyp.le (inv_nonneg.mpr hT.le)] at h'
      calc
        f y ≤ c * (y^p * (T⁻¹)^p) * f T := h'
        _ = B*y^p := by dsimp [B]; ring
        _ ≤ (A+B)*y^p := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hAp) hypow
  let F (x : Real) := ∫ y in Ioi x, f y
  let C : Real := -1/(rho+1)
  have hC : 0 < C := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hD : Tendsto (fun x : Real => ∫ y in Ioi (1:Real), f (x*y)/f x)
      atTop (nhds C) := by
    have hID : (∫ y in Ioi (1:Real), y^rho) = C := by
      rw [integral_Ioi_rpow_of_lt hrho zero_lt_one]
      simp [C]
    rw [← hID]
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure Real).restrict (Ioi 1))
      (fun y : Real => ((2:Real)^p)⁻¹ * y^p) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall (fun x =>
        ((hMeas.comp (measurable_const.mul measurable_id)).div measurable_const).aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop T] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy' : 1 < y := hy
      have hxp : 0 < x := hT.trans_le hx
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hR.1 _ (by positivity)).le (hR.1 _ hxp).le)]
      exact hbd x hx y hy'
    · exact (integrableOn_Ioi_rpow_of_lt hp1 zero_lt_one).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy' : (1:Real) < y := hy
      simpa only [mul_comm] using hR.2 y (zero_lt_one.trans hy')
  have hScale : ∀ x : Real, 0 < x → (∫ y in Ioi (1:Real), f (x*y)/f x) = F x / (x * f x) := by
    intro x hx
    rw [integral_div,integral_comp_mul_left_Ioi f 1 hx,mul_one,smul_eq_mul]
    dsimp [F]
    field_simp [hx.ne',(hR.1 x hx).ne']
  have hLim : Tendsto (fun x : Real => F x/(x*f x)) atTop (nhds C) := by
    apply hD.congr'
    filter_upwards [eventually_gt_atTop (0:Real)] with x hx
    exact hScale x hx
  refine ⟨hLim,⟨?_,?_⟩⟩
  · intro x hx
    obtain ⟨y,hy,hqy⟩ := ((eventually_gt_atTop x).and
      (hLim.eventually (Ioi_mem_nhds hC))).exists
    have hyp : 0 < y := hx.trans hy
    have hyF : 0 < F y := by
      have hh : 0 * (y * f y) < F y := (lt_div_iff₀ (mul_pos hyp (hR.1 y hyp))).mp hqy
      simpa using hh
    refine hyF.trans_le ?_
    apply setIntegral_mono_set (hInt x hx)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact (hR.1 z (hx.trans hz)).le
    · exact Eventually.of_forall (Ioi_subset_Ioi hy.le)
  · intro a ha
    have ht : Tendsto (fun x : Real => a*x) atTop atTop := tendsto_id.const_mul_atTop ha
    have hratio := (((hLim.comp ht).div hLim hC.ne').mul
      ((hR.2 a ha).const_mul a))
    rw [div_self hC.ne',one_mul] at hratio
    have hPow : a * a^rho = a^(rho+1) := by rw [Real.rpow_add ha,Real.rpow_one,mul_comm]
    rw [hPow] at hratio
    apply hratio.congr'
    filter_upwards [eventually_gt_atTop (0:Real)] with x hx
    have hax : 0 < a*x := mul_pos ha hx
    change (F (a*x)/(a*x*f (a*x)))/(F x/(x*f x)) *
      (a*(f (a*x)/f x)) = F (a*x)/F x
    by_cases hfx : F x = 0
    · simp [hfx]
    · field_simp [hfx,ha.ne',hx.ne',(hR.1 x hx).ne',(hR.1 _ hax).ne'] <;> ring

open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem unkilledPassageFiniteIffPositiveTimeExceedanceV1
    {W : Type} (X : NNReal → W → Real) (x : Real) (w : W) :
    Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w ↔
    ∃ t : NNReal, 0 < t ∧ x < X t w := by
  change sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
    {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w}) ≠ ⊤ ↔ _
  constructor
  · intro h
    by_contra! hn
    have he : {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w} = ∅ := by
      ext t
      simp only [mem_setOf_eq,notMem_empty,iff_false]
      intro ht
      exact (not_lt_of_ge (hn t ht.1)) ht.2.2
    rw [he,image_empty,sInf_empty] at h
    exact h rfl
  · rintro ⟨t,ht,hxt⟩
    have hle : sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w}) ≤ (t : WithTop NNReal) :=
      sInf_le (mem_image_of_mem _ ⟨ht,WithTop.coe_lt_top _,hxt⟩)
    exact (hle.trans_lt (WithTop.coe_lt_top _)).ne

private theorem unkilledRuinTailAntitoneV1
    {W : Type} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
    (X : NNReal → W → Real) :
    Antitone (fun x : Real => (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w}).toReal) := by
  intro x y hxy
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro w hw
  obtain ⟨t,ht,hyt⟩ := (unkilledPassageFiniteIffPositiveTimeExceedanceV1 X y w).mp hw
  exact (unkilledPassageFiniteIffPositiveTimeExceedanceV1 X x w).mpr ⟨t,ht,hxy.trans_lt hyt⟩

open Filter Set
open scoped Topology
set_option autoImplicit false

private theorem monotonePositiveRatioPreservesRegularVariationV1
    (F G : Real → Real) (rho C : Real) (hC : 0 < C)
    (hG : Kyprianou.Ch05.RegularlyVaryingAtInfinity G rho)
    (hMon : ∀ x y : Real, 0 < x → x ≤ y → F y ≤ F x)
    (hLim : Tendsto (fun x : Real => F x / G x) atTop (nhds C)) :
    Kyprianou.Ch05.RegularlyVaryingAtInfinity F rho := by
  have hF (x : Real) (hx : 0 < x) : 0 < F x := by
    obtain ⟨y,hy,hqy⟩ := ((eventually_gt_atTop x).and (hLim.eventually (Ioi_mem_nhds hC))).exists
    have hGy := hG.1 y (hx.trans hy)
    have hpy : 0 * G y < F y := (lt_div_iff₀ hGy).mp hqy
    exact (show 0 < F y by simpa using hpy).trans_le (hMon x y hx hy.le)
  let Cg : Real → Real := fun x => C * G x
  have hCgPos (x : Real) (hx : 0 < x) : 0 < Cg x := mul_pos hC (hG.1 x hx)
  have hCg : Kyprianou.Ch05.RegularlyVaryingAtInfinity Cg rho := by
    refine ⟨hCgPos,?_⟩
    intro a ha
    apply (hG.2 a ha).congr'
    exact Eventually.of_forall (fun x => (mul_div_mul_left _ _ hC.ne').symm)
  have hh : Tendsto (fun x : Real => F x / Cg x) atTop (nhds (1:Real)) := by
    have hp := hLim.div_const C
    rw [div_self hC.ne'] at hp
    apply hp.congr'
    exact Eventually.of_forall (fun x => by
      dsimp [Cg]
      by_cases hx : G x = 0
      · simp [hx]
      · field_simp [hx,hC.ne'])
  exact Kyprianou.Ch07.regularlyVaryingAtInfinity_of_tendsto_ratio_one hF hCgPos hh hCg

private theorem levyJumpRegularVariationIntegratedTailV1
    (Pi : Measure Real) (alpha : Real) (ha : 0 < alpha)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (Pi (Ioi x)).toReal) (-(alpha+1))) :
    Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => ∫ y in Ioi x, (Pi (Ioi y)).toReal) (-alpha) := by
  let f (x : Real) := (Pi (Ioi x)).toReal
  have hMon : ∀ x y : Real, 0 < x → x ≤ y → f y ≤ f x := by
    intro x y hx hxy
    have hFin : Pi (Ioi x) ≠ ⊤ := by
      intro he
      have hh := hR.1 x hx
      change 0 < (Pi (Ioi x)).toReal at hh
      rw [he,ENNReal.toReal_top] at hh
      exact (lt_irrefl 0) hh
    exact ENNReal.toReal_mono hFin (measure_mono (Ioi_subset_Ioi hxy))
  have hMeas : Measurable f :=
    ((show Antitone (fun x : Real => Pi (Ioi x)) from fun a b hab =>
      measure_mono (Ioi_subset_Ioi hab)).measurable).ennreal_toReal
  have hh := (monotoneRegularVariationIntegratedTailV1 f (-(alpha+1)) (by linarith) hR hMon hMeas).2
  rwa [show -(alpha+1)+1 = -alpha by ring] at hh

theorem conditionalSourceRuinProbabilityRegularlyVaryingV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (alpha : Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hSpectralPositive : Pi (Set.Iio 0) = 0)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hAlpha : 0 < alpha)
    (hMeanFinite : Integrable (X 1) P)
    (hMeanNegative : (∫ omega, X 1 omega ∂P) < 0)
    (hRegularTail : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (Pi (Set.Ioi x)).toReal) (-(alpha + 1)))
    (hAsym : Tendsto (fun x : Real =>
      (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w}).toReal /
        (∫ y : Real in Set.Ioi x, (Pi (Set.Ioi y)).toReal ∂volume))
      atTop (nhds (1 / |∫ w, X 1 w ∂P|))) :
    let lifetime : Omega → WithTop NNReal := fun _ => ⊤
    let ruin : Real → Set Omega := fun x =>
      {omega | Kyprianou.Ch05.PassageFinite X lifetime x omega}
    let overshoot : Real → Omega → Real := fun x omega =>
      Kyprianou.Ch05.passageOvershoot X lifetime x omega
    let prejump : Real → Omega → Real := fun x omega =>
      Xleft (Kyprianou.Ch05.passageFiniteTime X lifetime x omega) omega
    let integratedTail : Real → Real := fun x =>
      ∫ y : Real in Set.Ioi x, (Pi (Set.Ioi y)).toReal ∂volume
    Kyprianou.Ch05.RegularlyVaryingAtInfinity
       (fun x : Real => (P (ruin x)).toReal) (-alpha) := by
  dsimp only
  have hC : 0 < 1 / |∫ w, X 1 w ∂P| := div_pos zero_lt_one
    (abs_pos.mpr hMeanNegative.ne)
  exact monotonePositiveRatioPreservesRegularVariationV1
    (fun x : Real => (P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w}).toReal)
    (fun x : Real => ∫ y : Real in Set.Ioi x, (Pi (Set.Ioi y)).toReal ∂volume)
    (-alpha) (1 / |∫ w, X 1 w ∂P|) hC
    (levyJumpRegularVariationIntegratedTailV1 Pi alpha hAlpha hRegularTail)
    (fun x y _ hxy => unkilledRuinTailAntitoneV1 P X hxy) hAsym

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (alpha : Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hSpectralPositive : Pi (Set.Iio 0) = 0)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hAlpha : 0 < alpha)
    (hMeanFinite : Integrable (X 1) P)
    (hMeanNegative : (∫ omega, X 1 omega ∂P) < 0)
    (hRegularTail : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (Pi (Set.Ioi x)).toReal) (-(alpha + 1))) :
    let lifetime : Omega → WithTop NNReal := fun _ => ⊤
    let ruin : Real → Set Omega := fun x =>
      {omega | Kyprianou.Ch05.PassageFinite X lifetime x omega}
    let overshoot : Real → Omega → Real := fun x omega =>
      Kyprianou.Ch05.passageOvershoot X lifetime x omega
    let prejump : Real → Omega → Real := fun x omega =>
      Xleft (Kyprianou.Ch05.passageFiniteTime X lifetime x omega) omega
    let integratedTail : Real → Real := fun x =>
      ∫ y : Real in Set.Ioi x, (Pi (Set.Ioi y)).toReal ∂volume
    Kyprianou.Ch05.RegularlyVaryingAtInfinity
       (fun x : Real => (P (ruin x)).toReal) (-alpha) := by
  exact conditionalSourceRuinProbabilityRegularlyVaryingV1 P X Xleft b sigma2 Pi alpha hX hTriplet
    hSpectralPositive hLeft hAlpha hMeanFinite hMeanNegative hRegularTail
    (Kyprianou.Ch07.ruinIntegratedTailAsymptotic P X Xleft b sigma2 Pi alpha hX hTriplet
      hSpectralPositive hLeft hAlpha hMeanFinite hMeanNegative hRegularTail)
