-- Prove2me | solution 1 for PlaceboDiscontinuity.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:36:57.875823+00:00
-- url     : https://prove2.me/submissions/f6865d67-643b-48d6-a0dd-6937e5cd7dab

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Set Matrix PlaceboDiscontinuity

-- Signed kernel law of large numbers adapted from the account proof of Proposition 2.
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {O : Design q} {P : Measure Ω}
    {X : ℕ → Ω → Obs q} {K : ℝ → ℝ} {ε c : ℝ}

private theorem lawD_prob (O : Design q) : IsProbabilityMeasure O.lawD := by
  constructor
  rw [Design.lawD, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact O.fD_total

private abbrev Mark (q : ℕ) := ℝ × Vec q × Vec q × ℝ

private theorem sideBase (s : Side) : sideFilter s = 𝓝[halfLine s] (0:ℝ) := by cases s <;> rfl

private theorem sideMeas (s : Side) : MeasurableSet (halfLine s) := by
  cases s; exact measurableSet_Ioi; exact measurableSet_Iio

private theorem sideScale (s : Side) {u h : ℝ} (hh : 0 < h) :
    h*u ∈ halfLine s ↔ u ∈ halfLine s := by
  cases s
  · exact mul_pos_iff_of_pos_left hh
  · change h * u < 0 ↔ u < 0
    exact ⟨fun hu => lt_of_not_ge fun h' => hu.not_ge (mul_nonneg hh.le h'), mul_neg_of_pos_of_neg hh⟩

private theorem oneSide {s : Side} {A : ℝ → ℝ} (hl : HasSideLim s A) :
    Tendsto A (sideFilter s) (𝓝 (sideLim s A)) := by
  have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
  obtain ⟨L,h⟩ := hl
  rw [sideLim,h.limUnder_eq]; exact h

private theorem nearSide {s : Side} (he : 0 < ε) : ∀ᶠ t in sideFilter s, t ∈ sideInt s ε := by
  cases s
  · exact Ioo_mem_nhdsGT he
  · exact Ioo_mem_nhdsLT (neg_lt_zero.mpr he)

private theorem sideSupport {s : Side} {p : ℝ → Prop} (hp : ∀ᶠ t in sideFilter s, p t)
    {h : ℕ → ℝ} (hc : Tendsto h atTop (𝓝[>] 0)) (R : ℝ) : ∀ᶠ n in atTop, ∀ u ∈ halfLine s, |u| ≤ R → p (h n * u) := by
  rw [sideBase] at hp
  obtain ⟨S,hS,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hp
  obtain ⟨r,hr,hrS⟩ := Metric.mem_nhds_iff.mp hS
  have hh := hc
  have hs := (show Tendsto (fun n => h n * R) atTop (𝓝 0) by
    simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const R).eventually (gt_mem_nhds hr)
  filter_upwards [hs,hh.eventually self_mem_nhdsWithin] with n hn hh' u hu hR
  change 0 < h n at hh'
  apply hsub
  refine ⟨hrS ?_,(sideScale s hh').mpr hu⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hh']
  exact (mul_le_mul_of_nonneg_left hR hh'.le).trans_lt hn

private theorem kernelShape (hk : Assumption8 K) {ξ : ℝ} (hξ : 0 < ξ) (i : Coord q) :
    Measurable (coordKernel K ξ i) ∧ ∃ R C : ℝ,
      (∀ u, R < |u| → coordKernel K ξ i u = 0) ∧ (∀ u, |coordKernel K ξ i u| ≤ C) := by
  obtain ⟨C,hC⟩ := hk.2.2.1
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  have hK := hk.2.2.2.2.2
  let b := if i.isB then ξ else 1
  have hb : 0 < b := by unfold b; split <;> positivity
  have h : coordKernel K ξ i = fun u => K (b*u) * (b*u)^i.pow := by
    ext u; unfold coordKernel b; split <;> simp
  rw [h]
  refine ⟨by fun_prop, R/b, |C| * |R|^i.pow, ?_, ?_⟩
  · intro u hu
    change K (b*u) * (b*u)^i.pow = 0
    rw [hR (b*u) (by rw [abs_mul,abs_of_pos hb,mul_comm]; exact (div_lt_iff₀ hb).mp hu),zero_mul]
  · intro u
    change |K (b*u) * (b*u)^i.pow| ≤ _
    by_cases hr : R < |b*u|
    · rw [hR _ hr,zero_mul,abs_zero]; positivity
    rw [abs_mul,abs_pow,abs_of_nonneg (hk.1 _)]
    exact mul_le_mul ((hC _).trans (le_abs_self _))
      (pow_le_pow_left₀ (abs_nonneg _) ((le_of_not_gt hr).trans (le_abs_self _)) _)
      (by positivity) (by positivity)

private theorem inD {s : Side} {t : ℝ} (h : t ∈ sideInt s ε) (d : ℝ) :
    d+t ∈ Dnbhd d ε := by
  cases s with
  | plus => exact Or.inr ⟨lt_add_of_pos_right _ h.1,add_lt_add_right h.2 _⟩
  | minus => exact Or.inl ⟨by rw [sub_eq_add_neg]; exact add_lt_add_right h.1 _, add_lt_of_neg_right _ h.2⟩

private def wt (K : ℝ → ℝ) (s : Side) (d h : ℝ) (k : ℕ) (x : ℝ) :=
  (⟨K,d,h,h⟩ : Tuning).wt s h (x,(0 : Mark 0)) * ((x-d)/h)^k

private def sg (s : Side) (k : ℕ) : ℝ := match s with | .plus => 1 | .minus => (-1)^k

private theorem wtAbs (hk : Assumption8 K) (s : Side) (k : ℕ) (d x : ℝ) {h : ℝ} (hp : 0 < h) :
    |wt K s d h k x| = sg s k * wt K s d h k x := by
  have hp' := hk.1 (|x-d| / h)
  simp only [wt,Tuning.wt,Obs.D]
  cases s with
  | plus =>
    by_cases hx : d ≤ x
    · have := sub_nonneg.mpr hx
      simp only [Tuning.sideInd,if_pos hx,sg,one_mul]; exact abs_of_nonneg (by positivity)
    · simp [Tuning.sideInd,hx]
  | minus =>
    by_cases hx : x < d
    · simp only [Tuning.sideInd,if_pos hx,sg,abs_mul,abs_pow,abs_inv,abs_of_pos hp,
        abs_of_nonneg hp',abs_one,abs_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr hx) hp)]; rw [neg_pow]; ring
    · simp [Tuning.sideInd,hx]

private theorem wtMeas (hk : Assumption8 K) (s : Side) (d h : ℝ) (k : ℕ) : Measurable (wt K s d h k) := by
  have hi : Measurable ((⟨K,d,h,h⟩ : Tuning).sideInd s) := by
    cases s
    · exact Measurable.ite measurableSet_Ici measurable_const measurable_const
    · exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hm := hk.2.2.2.2.2
  exact (((measurable_const.mul hi).mul (hm.comp (show Measurable (fun x : ℝ => |x-d|/h) by fun_prop))).mul (by fun_prop))

private theorem wtBound (hk : Assumption8 K) (s : Side) (k : ℕ) :
    ∃ B : ℝ, ∀ d h x : ℝ, 0 < h → |wt K s d h k x| ≤ B/h := by
  obtain ⟨_,_,C,_,hb⟩ := kernelShape hk one_pos (⟨false,k,none,none⟩ : Coord 0)
  refine ⟨C, fun d h x hp => ?_⟩
  have hc := hb (|x-d|/h)
  change |K _ * (|x-d|/h)^k| ≤ C at hc
  have hi : |(⟨K,d,h,h⟩ : Tuning).sideInd s x| ≤ 1 := by
    cases s <;> simp only [Tuning.sideInd] <;> split <;> simp
  rw [abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ |x-d|/h)] at hc
  simp only [wt,Tuning.wt,Obs.D,abs_mul,abs_pow,abs_div,abs_of_pos hp,abs_inv]
  rw [mul_assoc,mul_assoc,div_eq_inv_mul C]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_of_le_one_left (by positivity) hi).trans hc

private theorem wtLoc (hk : Assumption8 K) (O : Design q) (s : Side) (k : ℕ)
    {h : ℕ → ℝ} (hc : Tendsto h atTop (𝓝[>] 0)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᵐ d ∂O.lawD, wt K s O.dstar (h n) k d = 0 ∨ d ∈ Dnbhd O.dstar ε := by
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  have hs := (show Tendsto (fun n => h n * R) atTop (𝓝 0) by
    simpa using (tendsto_nhdsWithin_iff.mp hc).1.mul_const R).eventually (gt_mem_nhds he)
  filter_upwards [hs,hc.eventually self_mem_nhdsWithin] with n hn hp
  change h n * R < ε at hn
  change 0 < h n at hp
  have hne : ∀ᵐ d ∂O.lawD, d ≠ O.dstar := by unfold Design.lawD; exact Measure.ae_ne _ _
  filter_upwards [hne] with d hd
  by_cases hi : |d-O.dstar| < ε
  · right; rw [abs_lt] at hi
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · exact Or.inl ⟨by linarith [hi.1],hlt⟩
    · exact Or.inr ⟨hgt,by linarith [hi.2]⟩
  · have hr : R < |d-O.dstar|/h n := by rw [lt_div_iff₀ hp]; nlinarith
    left; simp [wt,Tuning.wt,Obs.D,hR _ (hr.trans_le (le_abs_self _))]

private theorem wtLimit (O : Design q) (hk : Assumption8 K) (s : Side) (k : ℕ)
    {h : ℕ → ℝ} (hc : Tendsto h atTop (𝓝[>] 0)) (he : 0 < ε) (hl : O.MeanLimits)
    (A : ℕ → ℝ → ℝ) (hm : ∀ n, Measurable (A n))
    (hb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dnbhd O.dstar ε, |A n d| ≤ N)
    (L : ℝ) (ht : ∀ u ∈ halfLine s, Tendsto (fun n => A n (O.dstar+h n*u)) atTop (𝓝 L)) :
    Tendsto (fun n => ∫ d, wt K s O.dstar (h n) k d * A n d ∂O.lawD)
      atTop (𝓝 (O.fSide s * kgam K s k 1 * L)) := by
  obtain ⟨_,R,C,hr,hb'⟩ := kernelShape hk one_pos (⟨false,k,none,none⟩ : Coord 0)
  let H := fun u => K u * u^k
  change ∀ u, R < |u| → H u = 0 at hr
  change ∀ u, |H u| ≤ C at hb'
  have hK := hk.2.2.2.2.2
  obtain ⟨N,hN⟩ := hb
  let V := fun n u => H u * (O.fD (O.dstar + h n*u) * A n (O.dstar + h n*u))
  have hp := hc.eventually self_mem_nhdsWithin
  have heq : (fun n => ∫ u in halfLine s, V n u) =ᶠ[atTop]
      (fun n => ∫ d, wt K s O.dstar (h n) k d * A n d ∂O.lawD) := by
    filter_upwards [hp] with n hn
    change 0 < h n at hn
    rw [Design.lawD, integral_withDensity_eq_integral_toReal_smul O.fD_measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (O.fD_nonneg _), smul_eq_mul]
    let G := fun t => O.fD (O.dstar+t) * (wt K s O.dstar (h n) k (O.dstar+t) * A n (O.dstar+t))
    have sc : (∫ t, G t) = ∫ u, h n * G (h n*u) := by
      rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
          abs_of_pos (inv_pos.mpr hn), ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
    conv_rhs => rw [← integral_add_left_eq_self _ O.dstar]
    rw [sc, ← integral_indicator (sideMeas s)]
    apply integral_congr_ae
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with u hu
    have hsym : K |u| = K u := by rcases le_total 0 u with h | h; rw [abs_of_nonneg h]; rw [abs_of_nonpos h,hk.2.1]
    have hside : (⟨K,O.dstar,h n,h n⟩ : Tuning).sideInd s (O.dstar+h n*u) =
        (halfLine s).indicator (fun _ => (1:ℝ)) u := by
      cases s <;> rcases lt_or_gt_of_ne hu with h' | h' <;>
        simp [Tuning.sideInd,halfLine,Set.indicator,h'.not_gt,h',
          show h n * u < 0 ↔ u < 0 from ⟨fun h => lt_of_not_ge fun h' => h.not_ge (mul_nonneg hn.le h'),mul_neg_of_pos_of_neg hn⟩,
          show 0 ≤ h n * u ↔ 0 ≤ u by exact mul_nonneg_iff_of_pos_left hn]
    simp only [G,V,H,wt,Tuning.wt,Obs.D,hside,add_sub_cancel_left,abs_mul,abs_of_pos hn,
      mul_div_cancel_left₀ _ hn.ne',hsym]
    by_cases hh : u ∈ halfLine s
    · simp only [indicator_of_mem hh]; field_simp
    · simp only [indicator_of_notMem hh]; ring
  apply Tendsto.congr' heq
  let B := (Icc (-|R|) |R|).indicator (fun _ : ℝ => |C| * ((|O.fSide s| + 1)*|N|))
  have hib : Integrable B volume := by
    unfold B; rw [integrable_indicator_iff measurableSet_Icc]; exact integrableOn_const measure_Icc_lt_top.ne
  have hfd := oneSide (hl s).1
  have hdf : ∀ᶠ t in sideFilter s, |O.fD (O.dstar+t)| < |O.fSide s| + 1 :=
    hfd.abs.eventually (gt_mem_nhds (by change |O.fSide s| < |O.fSide s| + 1; linarith))
  have he' : O.fSide s * kgam K s k 1 * L = ∫ u in halfLine s, H u * (O.fSide s * L) := by
    rw [integral_mul_const,kgam]; simp only [H,pow_one,mul_comm (K _)]
    ring
  rw [he']
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hib.integrableOn ?_
  · have hd := O.fD_measurable
    exact Eventually.of_forall fun n => (show Measurable (V n) by unfold V H; fun_prop).aestronglyMeasurable
  · filter_upwards [sideSupport ((nearSide he).and hdf) hc R,hN] with n hn hN'
    filter_upwards [ae_restrict_mem (sideMeas s)] with u hu
    by_cases hR : |u| ≤ R
    · have hmem := abs_le.mp (hR.trans (le_abs_self _))
      have hx := hn u hu hR
      unfold B V
      rw [indicator_of_mem (show u ∈ Icc (-|R|) |R| from hmem)]
      simp only [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul ((hb' u).trans (le_abs_self _)) (mul_le_mul hx.2.le
        ((hN' _ (inD hx.1 _)).trans (le_abs_self _)) (by positivity) (by positivity)) (by positivity) (by positivity)
    · simp only [V,hr u (lt_of_not_ge hR),zero_mul,norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · filter_upwards [ae_restrict_mem (sideMeas s)] with u hu
    have htu : Tendsto (fun n => h n * u) atTop (sideFilter s) := by
      rw [sideBase]
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_iff.mp hc).1.mul_const u, ?_⟩
      filter_upwards [hp] with n hn using (sideScale s hn).mpr hu
    exact (((hfd.comp htu).mul (ht u hu)).const_mul (H u))

private theorem mean_weighted (hk : Assumption8 K) {h : ℕ → ℝ} (hc : Tendsto h atTop (𝓝[>] 0)) (he : 0 < ε)
    (hl : O.MeanLimits) (s : Side) (k : ℕ) (f : ℕ → Mark q → ℝ)
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n d, d ∈ Dnbhd O.dstar ε → Integrable (f n) (O.obs d))
    (hb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dnbhd O.dstar ε, O.condE (fun y => |f n y|) d ≤ N)
    (L : ℝ) (ht : ∀ u ∈ halfLine s, Tendsto (fun n => O.condE (f n) (O.dstar + h n * u)) atTop (𝓝 L)) :
    (∀ᶠ n in atTop, Integrable (fun o : Obs q => wt K s O.dstar (h n) k o.D * f n o.2) O.law) ∧
    Tendsto (fun n => ∫ o : Obs q, wt K s O.dstar (h n) k o.D * f n o.2 ∂O.law)
      atTop (𝓝 (O.fSide s * kgam K s k 1 * L)) ∧
    ∃ D, ∀ᶠ n in atTop, (∫ o : Obs q, |wt K s O.dstar (h n) k o.D * f n o.2| ∂O.law) ≤ D := by
  let := lawD_prob O
  obtain ⟨B,hB⟩ := wtBound hk s k
  obtain ⟨N,hN⟩ := hb
  let w := fun n => wt K s O.dstar (h n) k
  have hp : ∀ᶠ n in atTop, 0 < h n := hc.eventually self_mem_nhdsWithin
  have hloc := wtLoc hk O s k hc he
  have hi' : ∀ᶠ n in atTop, Integrable (fun o : Obs q => w n o.D * f n o.2) O.law := by
    filter_upwards [hp,hloc,hN] with n hn hevent hN'
    have hmeas : Measurable (fun o : Obs q => w n o.D * f n o.2) :=
      ((wtMeas hk s _ _ _).comp measurable_fst).mul ((hm n).comp measurable_snd)
    apply (Measure.integrable_compProd_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hevent] with d hd
      change Integrable (fun y => w n d * f n y) _
      rcases hd with hw | hmem
      · simp [w,hw]
      · exact (hi n d hmem).const_mul _
    · refine (integrable_const (B / h n * |N|)).mono'
        (hmeas.stronglyMeasurable.norm.integral_kernel_prod_right').aestronglyMeasurable ?_
      filter_upwards [hevent] with d hd
      change ‖∫ y, ‖w n d * f n y‖ ∂O.obs d‖ ≤ _
      have hb' := hB O.dstar _ d hn
      change |w n d| ≤ _ at hb'
      simp only [Real.norm_eq_abs, abs_mul, integral_const_mul, abs_abs]
      rcases hd with hw | hmem
      · unfold w; rw [hw, abs_zero, zero_mul]; exact mul_nonneg ((abs_nonneg _).trans hb') (abs_nonneg _)
      · rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
        exact mul_le_mul hb' ((hN' _ hmem).trans (le_abs_self _))
          (integral_nonneg fun _ => abs_nonneg _) ((abs_nonneg _).trans hb')
  refine ⟨hi', ?_, ?_⟩
  · have hN'' : ∀ᶠ n in atTop, ∀ d ∈ Dnbhd O.dstar ε, |O.condE (f n) d| ≤ N := by
      filter_upwards [hN] with n hn d hd
      exact (abs_integral_le_integral_abs).trans (hn d hd)
    refine (wtLimit O hk s k hc he hl (fun n => O.condE (f n))
      (fun n => (hm n).stronglyMeasurable.integral_kernel.measurable) ⟨N,hN''⟩ L ht).congr' ?_
    filter_upwards [hi'] with n hn
    rw [Design.law, Measure.integral_compProd hn]
    simp only [Obs.D, integral_const_mul, Design.condE, w]
  · have hlim := wtLimit O hk s k hc he hl (fun _ _ => sg s k * N) (fun _ => measurable_const)
      ⟨|sg s k * N|,Eventually.of_forall fun _ _ _ => le_rfl⟩ (sg s k * N) (fun _ _ => tendsto_const_nhds)
    let U := O.fSide s * kgam K s k 1 * (sg s k * N)
    refine ⟨U + 1, ?_⟩
    filter_upwards [hlim.eventually (gt_mem_nhds (show U < U+1 by linarith)),hi',hN,hloc,hp]
      with n hn hI hn' hevent hpos
    rw [Design.law,Measure.integral_compProd hI.abs]
    refine le_trans ?_ (le_of_lt hn)
    have hI' := ((Measure.integrable_compProd_iff hI.aestronglyMeasurable).mp hI).2
    have hiw : Integrable (w n) O.lawD := (integrable_const (B/h n)).mono'
      (wtMeas hk s _ _ _).aestronglyMeasurable (Eventually.of_forall fun d => by
        rw [Real.norm_eq_abs]; exact hB _ _ _ hpos)
    simp only [Real.norm_eq_abs] at hI'
    refine integral_mono_ae hI' (hiw.mul_const _) ?_
    filter_upwards [hevent] with d hd
    change (∫ y, |w n d * f n y| ∂O.obs d) ≤ w n d * (sg s k * N)
    simp only [abs_mul,integral_const_mul]
    rcases hd with hw | hmem
    · simp [w,hw]
    · refine (mul_le_mul_of_nonneg_left (hn' d hmem) (abs_nonneg (w n d))).trans_eq ?_
      rw [show |w n d| = _ from wtAbs hk s k O.dstar d hpos]; unfold w; ring

private theorem iid_concentrate (hX : IsIIDSample P X O) (f : ℕ → Obs q → ℝ)
    (hf : ∀ n, Measurable (f n)) (B : ℕ → ℝ)
    (hb : ∀ᶠ n in atTop, ∀ o, |f n o| ≤ B n)
    (D : ℝ) (hD : ∀ᶠ n in atTop, (∫ o, |f n o| ∂O.law) ≤ D)
    (hB : Tendsto (fun n => B n * D / n) atTop (𝓝 0))
    (L : ℝ) (ht : Tendsto (fun n => ∫ o, f n o ∂O.law) atTop (𝓝 L)) :
    ConvInProb P (fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f n (X i ω)) L := by
  let := hX.1
  intro δ hδ
  have hd : 0 < δ / 2 := by positivity
  have hlim : Tendsto (fun n => ENNReal.ofReal (B n * D / n / (δ/2)^2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hB.div_const ((δ/2)^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hD,hb, eventually_gt_atTop 0, (Metric.tendsto_nhds.mp ht) _ hd] with n hd' hbn hn hmean
  rw [Real.dist_eq] at hmean
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let Y := fun i => f n ∘ X i
  have hY : ∀ i, MemLp (Y i) 2 P := fun i => MemLp.of_bound
      ((hf n).comp (hX.2.1 i)).aestronglyMeasurable (B n)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbn _)
  have hsum := memLp_finsetSum' (Finset.range n) (f := Y) (fun i _ => hY i)
  let S := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i
  have hm : (∫ ω, S ω ∂P) = ∫ o, f n o ∂O.law := by
    have hy : ∀ i, (∫ ω, Y i ω ∂P) = ∫ o, f n o ∂O.law := by
      intro i
      rw [← hX.2.2.1 i, integral_map (hX.2.1 i).aemeasurable (hf n).aestronglyMeasurable]; rfl
    simp only [S, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hY i).integrable (by norm_num))]
    simp [hy, hn'.ne']
  have hv : variance S P ≤ B n * D / n := by
    have hv' : ∀ i, variance (Y i) P ≤ B n * D := by
      intro i
      apply (variance_le_expectation_sq (hY i).1).trans
      have hi := (hY i).integrable (by norm_num)
      refine (integral_mono (hY i).integrable_sq (hi.abs.const_mul (B n)) ?_).trans ?_
      · intro ω
        change Y i ω ^ 2 ≤ B n * |Y i ω|
        rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right (hbn (X i ω)) (abs_nonneg _)
      · rw [integral_const_mul]
        have he : (∫ ω, |Y i ω| ∂P) = ∫ o, |f n o| ∂O.law := by
          rw [← hX.2.2.1 i, integral_map (hX.2.1 i).aemeasurable (hf n).abs.aestronglyMeasurable]; rfl
        rw [he]
        exact mul_le_mul_of_nonneg_left hd' ((abs_nonneg _).trans (hbn 0))
    have hi : Set.Pairwise (↑(Finset.range n) : Set ℕ) (fun i j => IndepFun (Y i) (Y j) P) := by
      intro i _ j _ hij
      exact (hX.2.2.2.indepFun hij).comp (hf n) (hf n)
    rw [show S = _ from rfl, variance_smul, IndepFun.variance_sum (fun i _ => hY i) hi]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.range n)
      (fun i _ => hv' i)) (sq_nonneg _)).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    apply le_of_eq; field_simp
  refine (measure_mono ?_).trans ((meas_ge_le_variance_div_sq (X := S)
    (hsum.const_smul (n:ℝ)⁻¹) hd).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hv (sq_nonneg _))))
  intro ω hω
  change δ ≤ |(n:ℝ)⁻¹ * (∑ i ∈ Finset.range n, f n (X i ω)) - L| at hω
  change δ/2 ≤ |S ω - ∫ a, S a ∂P|
  rw [hm]
  have ht' := abs_sub_le (S ω) (∫ o, f n o ∂O.law) L
  simp only [S, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Y, Function.comp_apply] at ht' ⊢
  linarith

private theorem perturb (hX : IsIIDSample P X O) (f g : ℕ → Obs q → ℝ) (L : ℝ)
    (hc : ConvInProb P (fun n ω => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, g n (X i ω)) L)
    (hi : ∀ᶠ n in atTop, Integrable (fun o => |f n o - g n o|) O.law)
    (ht : Tendsto (fun n => ∫ o, |f n o - g n o| ∂O.law) atTop (𝓝 0)) :
    ConvInProb P (fun n ω => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, f n (X i ω)) L := by
  let := hX.1
  intro δ hδ
  have hd : 0 < δ/2 := by positivity
  let T := fun n o => |f n o - g n o|
  let U := fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, T n (X i ω)
  let V := fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, g n (X i ω)
  have ht' : Tendsto (fun n => P {ω | δ/2 ≤ U n ω}) atTop (𝓝 0) := by
    have hlim := ENNReal.tendsto_ofReal (ht.div_const (δ/2))
    rw [zero_div, ENNReal.ofReal_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hi, eventually_gt_atTop 0] with n hn hn'
    have hne : (n:ℝ) ≠ 0 := by positivity
    have hm (i : ℕ) : Integrable (T n) (P.map (X i)) := by rw [hX.2.2.1 i]; exact hn
    have hi' (i : ℕ) : Integrable (fun ω => T n (X i ω)) P := (hm i).comp_measurable (hX.2.1 _)
    have hU : Integrable (U n) P := (integrable_finsetSum _ (fun i _ => hi' i)).const_mul _
    have heq : (∫ ω, U n ω ∂P) = ∫ o, T n o ∂O.law := by
      have hm' (i : ℕ) : (∫ ω, T n (X i ω) ∂P) = ∫ o, T n o ∂O.law := by
        rw [← hX.2.2.1 i, integral_map (hX.2.1 i).aemeasurable (hm i).aestronglyMeasurable]
      unfold U
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi' i)]; simp [hm',hne]
    have hnn : 0 ≤ᵐ[P] U n := Eventually.of_forall fun ω => by
      change 0 ≤ U n ω; unfold U T; positivity
    have hmark := mul_meas_ge_le_integral_of_nonneg hnn hU (δ/2)
    rw [heq, mul_comm] at hmark
    exact (ofReal_measureReal (μ := P) (s := {ω | δ/2 ≤ U n ω})).symm.le.trans
      (ENNReal.ofReal_le_ofReal ((le_div_iff₀ hd).mpr hmark))
  have hlim := ht'.add (hc _ hd)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  change δ/2 ≤ U n ω ∨ δ/2 ≤ |V n ω - L|
  have hle : |(n:ℝ)⁻¹ * (∑ i ∈ Finset.range n, f n (X i ω)) - V n ω| ≤ U n ω := by
    unfold U V T
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  change δ ≤ |(n:ℝ)⁻¹ * (∑ i ∈ Finset.range n, f n (X i ω)) - L| at hω
  have := abs_sub_le ((n:ℝ)⁻¹ * (∑ i ∈ Finset.range n, f n (X i ω))) (V n ω) L
  by_contra! h; linarith

set_option maxHeartbeats 800000 in
private theorem weighted (hX : IsIIDSample P X O) (hk : Assumption8 K) {h : ℕ → ℝ} (hc : Tendsto h atTop (𝓝[>] 0))
    (hnh : Tendsto (fun n : ℕ => (n:ℝ)*h n) atTop atTop) (s : Side)
    (he : 0 < ε) (hl : O.MeanLimits) (k : ℕ)
    (f : Mark q → ℝ) (hm : Measurable f)
    (hi : ∀ d ∈ Dnbhd O.dstar ε, Integrable f (O.obs d))
    (hui : O.UIOn f (Dnbhd O.dstar ε))
    (hlim : HasSideLim s (fun t => O.condE f (O.dstar+t))) :
    ConvInProb P (fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      wt K s O.dstar (h n) k (X i ω).D * f (X i ω).2)
      (O.fSide s * kgam K s k 1 * sideLim s (fun t => O.condE f (O.dstar+t))) := by
  let H := fun n : ℕ => Real.sqrt (n*h n)
  let E := fun n => {y | H n < |f y|}
  let g := fun n => (E n)ᶜ.indicator f
  let t := fun n => (E n).indicator (fun y => |f y|)
  have hE (n) : MeasurableSet (E n) := measurableSet_lt measurable_const hm.abs
  have hgm (n) : Measurable (g n) := hm.indicator (hE n).compl
  have htm (n) : Measurable (t n) := hm.abs.indicator (hE n)
  have hgi (n) (d) (hd : d ∈ Dnbhd O.dstar ε) : Integrable (g n) (O.obs d) :=
    (hi d hd).indicator (hE n).compl
  have hti (n) (d) (hd : d ∈ Dnbhd O.dstar ε) : Integrable (t n) (O.obs d) :=
    (hi d hd).abs.indicator (hE n)
  have htpos (n y) : 0 ≤ t n y := by unfold t; exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  have herr (n y) : |f y - g n y| = t n y := by
    by_cases hy : y ∈ E n <;> simp [g,t,hy]
  have hH : Tendsto H atTop atTop := Real.tendsto_sqrt_atTop.comp hnh
  have ht0 : ∀ η > 0, ∀ᶠ n in atTop, ∀ d ∈ Dnbhd O.dstar ε, O.condE (t n) d < η := by
    intro η hη
    obtain ⟨M,hM⟩ := hui η hη
    filter_upwards [hH.eventually (eventually_ge_atTop M)] with n hn d hd
    unfold Design.condE t
    rw [integral_indicator (hE n)]
    refine lt_of_le_of_lt ?_ (hM d hd)
    exact setIntegral_mono_set (hi d hd).abs.integrableOn
      (Eventually.of_forall fun y => abs_nonneg _) (Eventually.of_forall fun y hy => hn.trans_lt hy)
  have htu (u : ℝ) (hu : u ∈ halfLine s) : Tendsto (fun n => h n * u) atTop (sideFilter s) := by
    have hh := hc
    rw [sideBase]
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const u, ?_⟩
    filter_upwards [hh.eventually self_mem_nhdsWithin] with n hn using (sideScale s hn).mpr hu
  have hev (u : ℝ) (hu : u ∈ halfLine s) : ∀ᶠ n in atTop, O.dstar + h n * u ∈ Dnbhd O.dstar ε := by
    filter_upwards [(htu u hu).eventually (nearSide he)] with n hn
    exact inD hn _
  have htl (u : ℝ) (hu : u ∈ halfLine s) : Tendsto (fun n => O.condE (t n) (O.dstar + h n*u)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hev u hu,ht0 η hη] with n hd hn
    rw [Real.dist_eq, sub_zero, Design.condE, abs_of_nonneg (integral_nonneg (f := t n) (htpos n))]
    exact hn _ hd
  have htb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dnbhd O.dstar ε, O.condE (fun y => |t n y|) d ≤ N := by
    refine ⟨1, ?_⟩
    filter_upwards [ht0 1 one_pos] with n hn d hd
    simp only [abs_of_nonneg (htpos n _)]
    exact (hn d hd).le
  have hgb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dnbhd O.dstar ε, O.condE (fun y => |g n y|) d ≤ N := by
    obtain ⟨M,hM⟩ := hui 1 one_pos
    let S := {y | M < |f y|}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hm.abs
    refine ⟨|M|+1, Eventually.of_forall fun n d hd => ?_⟩
    have hi' := (hi d hd).abs.indicator hS
    refine (integral_mono (hgi n d hd).abs ((integrable_const |M|).add hi') ?_).trans ?_
    · intro y
      change |g n y| ≤ |M| + S.indicator (fun z => |f z|) y
      have hle : |g n y| ≤ |f y| := by by_cases hy : y ∈ E n <;> simp [g,hy]
      refine hle.trans ?_
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]; exact le_add_of_nonneg_left (abs_nonneg _)
      · rw [indicator_of_notMem hy, add_zero]; exact (le_of_not_gt hy).trans (le_abs_self _)
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) hi', integral_indicator hS]
      simpa using add_le_add_right (hM d hd).le |M|
  let L := sideLim s (fun t => O.condE f (O.dstar + t))
  have hgl (u : ℝ) (hu : u ∈ halfLine s) : Tendsto (fun n => O.condE (g n) (O.dstar + h n*u)) atTop (𝓝 L) := by
    have hfl' := (oneSide hlim).comp (htu u hu)
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hev u hu,ht0 (η/2) (half_pos hη), Metric.tendsto_nhds.mp hfl' _ (half_pos hη)] with n hd hn hl'
    let d := O.dstar + h n * u
    have hdist : dist (O.condE f d) (O.condE (g n) d) < η/2 := by
      rw [Real.dist_eq, Design.condE, Design.condE, ← integral_sub (hi d hd) (hgi n d hd)]
      apply lt_of_le_of_lt abs_integral_le_integral_abs
      simp only [herr]; exact hn _ hd
    rw [dist_comm] at hdist
    exact lt_of_le_of_lt (dist_triangle _ (O.condE f d) _) (by simpa using add_lt_add hdist hl')
  let w := fun n => wt K s O.dstar (h n) k
  have hp : ∀ᶠ n in atTop, 0 < h n := hc.eventually self_mem_nhdsWithin
  have hwe : ∀ᶠ n in atTop, (fun o : Obs q => |w n o.D * f o.2 - w n o.D * g n o.2|) =
      (fun o : Obs q => sg s k * (w n o.D * t n o.2)) := by
    filter_upwards [hp] with n hn
    funext o
    rw [← mul_sub, abs_mul, herr, ← mul_assoc, show |w n o.D| = _ from wtAbs hk s k _ _ hn]
  obtain ⟨hit,htt,_⟩ := mean_weighted hk hc he hl s k t htm hti htb 0 htl
  rw [mul_zero] at htt
  obtain ⟨_,hgt,D,hD⟩ := mean_weighted hk hc he hl s k g hgm hgi hgb L hgl
  refine perturb hX (fun n o => w n o.D * f o.2) (fun n o => w n o.D * g n o.2)
    (O.fSide s * kgam K s k 1 * L) ?_ ?_ ?_
  · obtain ⟨B,hB⟩ := wtBound hk s k
    refine iid_concentrate hX (fun n o => w n o.D * g n o.2) (fun n => ((wtMeas hk s _ _ _).comp measurable_fst).mul
      ((hgm n).comp measurable_snd)) (fun n => B / h n * H n) ?_ D hD ?_ _ hgt
    · filter_upwards [hp] with n hn o
      have hle : |g n o.2| ≤ H n := by
        by_cases hy : o.2 ∈ E n
        · simpa [g,hy,H] using (Real.sqrt_nonneg ((n:ℝ)*h n))
        · simpa [g,hy] using (le_of_not_gt hy : |f o.2| ≤ H n)
      rw [abs_mul]
      exact mul_le_mul (hB _ _ _ hn) hle (abs_nonneg _) ((abs_nonneg _).trans (hB O.dstar _ o.D hn))
    · have lim := hH.inv_tendsto_atTop.const_mul (B*D)
      rw [mul_zero] at lim
      refine lim.congr' ?_
      filter_upwards [hp,eventually_gt_atTop 0] with n hn hn'
      have hnp : 0 < (n:ℝ) := by exact_mod_cast hn'
      simp only [Pi.inv_apply,H]
      have hx : 0 < (n:ℝ) * h n := mul_pos hnp hn
      rw [show B / h n * Real.sqrt (n * h n) * D / n = B * D * Real.sqrt (n*h n) / (n*h n) by ring]
      field_simp
      rw [Real.sq_sqrt hx.le, mul_assoc (B * D)]
  · filter_upwards [hwe,hit] with n hn hi'
    rw [hn]; exact hi'.const_mul _
  · have lim := htt.const_mul (sg s k)
    rw [mul_zero] at lim
    refine lim.congr' ?_
    filter_upwards [hwe] with n hn
    rw [hn,integral_const_mul]

private def probable (P : Measure Ω) : Filter (ℕ × Ω) where
  sets := {s | Tendsto (fun n => P {ω | (n,ω) ∉ s}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t h hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun _ => measure_mono fun _ he h' => he (hs h'))
  inter_sets := by
    intro s t h g
    change Tendsto (fun n => P {ω | (n,ω) ∉ s}) atTop (𝓝 0) at h
    change Tendsto (fun n => P {ω | (n,ω) ∉ t}) atTop (𝓝 0) at g
    have hu := h.add g
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => bot_le) (fun n => (measure_mono ?_).trans (measure_union_le _ _))
    intro ω hw
    change (n,ω) ∉ s ∨ (n,ω) ∉ t
    exact not_and_or.mp hw

private theorem highN : Tendsto Prod.fst (probable P) atTop := by
  refine tendsto_atTop.2 fun k => ?_
  change Tendsto (fun n => P {ω | ¬ k ≤ n}) atTop (𝓝 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn using by simp [hn]

private theorem cp {f : ℕ → Ω → ℝ} {a : ℝ} : ConvInProb P f a ↔
    Tendsto (fun z : ℕ × Ω => f z.1 z.2) (probable P) (𝓝 a) := by
  rw [ConvInProb, Metric.tendsto_nhds]
  refine forall_congr' fun δ => forall_congr' fun _ => ?_
  change _ ↔ Tendsto (fun n => P {ω | ¬ dist (f n ω) a < δ}) atTop (𝓝 0)
  simp only [not_lt, Real.dist_eq]

private theorem matLim {ι : Type*} {A : Matrix ι ι ℝ} {G : ℕ → Ω → Matrix ι ι ℝ}
    (hG : ConvInProbMat P G A) : Tendsto (fun z => G z.1 z.2) (probable P) (𝓝 A) :=
  by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have h := cp.mp (hG i j)
    exact h

private theorem bandwidth (hc : 0 < c) :
    Tendsto (bwSeq c) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_zero, Function.comp_def] using!
      ((tendsto_rpow_neg_atTop (show 0 < (1 / 5 : ℝ) by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul c
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change 0 < c * (n : ℝ) ^ (-(1/5 : ℝ))
    positivity

private theorem effective (hc : 0 < c) : Tendsto (fun n : ℕ => (n:ℝ)*bwSeq c n) atTop atTop := by
  have h := ((tendsto_rpow_atTop (show (0:ℝ) < 4/5 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply,bwSeq]
  rw [show (4:ℝ)/5 = 1 + -(1/5:ℝ) by norm_num, Real.rpow_add hp, Real.rpow_one]; ring

-- Conditional orthogonality follows from the account proof of Corollary 2.

section Structural
variable {𝒰 Hy Hw Ha : Type*} [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw]
    [MeasurableSpace Ha] {M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha} {Zε : Set (Vec q)}

private theorem keep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ] :
    μ.bind (fun a => (κ a).map (Prod.mk a)) = μ ⊗ₘ κ := by
  have hm : Measurable (fun a => (κ a).map (Prod.mk a)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.map_apply measurable_prodMk_left hs]
    exact Kernel.measurable_kernel_prodMk_left hs
  ext s hs
  rw [Measure.bind_apply hs hm.aemeasurable, Measure.compProd_apply hs]
  simp only [Measure.map_apply measurable_prodMk_left hs]

private def nz (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) (u : 𝒰) :=
  M.noise.comap (fun z => (d,z,u)) (by fun_prop)

private instance (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) (u : 𝒰) : IsMarkovKernel (nz M d u) := by
  unfold nz; infer_instance

private theorem duLaw (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) (u : 𝒰) :
    M.lawDU d u = M.zGivenDU (d,u) ⊗ₘ nz M d u := keep (M.zGivenDU (d,u)) (nz M d u)

private instance (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) (u : 𝒰) :
    IsProbabilityMeasure (M.lawDU d u) := by rw [duLaw]; infer_instance

private def du (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) :=
  (M.zGivenDU.comap (fun u => (d,u)) (by fun_prop)) ⊗ₖ
    (M.noise.comap (fun p : 𝒰 × Vec q => (d,p.2,p.1)) (by fun_prop))

private instance (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) : IsMarkovKernel (du M d) := by
  unfold du; infer_instance

private theorem duApply (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) (u : 𝒰) :
    du M d u = M.lawDU d u := by
  rw [duLaw]
  ext s hs
  rw [du,Kernel.compProd_apply hs,Measure.compProd_apply hs]; rfl

private theorem dLaw (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) :
    M.lawD d = M.lawU d ⊗ₘ du M d := by
  rw [← keep,Model.lawD]
  congr 1
  funext u
  have hk : (fun z => (M.noise (d,z,u)).map fun η => (u,z,η)) =
      fun z => ((nz M d u z).map (Prod.mk z)).map (Prod.mk u) := by
    funext z; rw [Measure.map_map measurable_prodMk_left measurable_prodMk_left]; rfl
  rw [hk,duApply,duLaw]
  have hm : Measurable (fun z => (nz M d u z).map (Prod.mk z)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.map_apply measurable_prodMk_left hs]
    exact Kernel.measurable_kernel_prodMk_left hs
  ext s hs
  have hm' : Measurable (fun z => ((nz M d u z).map (Prod.mk z)).map (Prod.mk u)) :=
    (Measure.measurable_map (Prod.mk u) measurable_prodMk_left).comp hm
  rw [Measure.bind_apply hs hm'.aemeasurable,
    Measure.map_apply measurable_prodMk_left hs,Measure.compProd_apply (measurable_prodMk_left hs)]
  simp only [Measure.map_apply measurable_prodMk_left hs,Measure.map_apply measurable_prodMk_left (measurable_prodMk_left hs)]

private instance (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ) : IsProbabilityMeasure (M.lawD d) := by
  rw [dLaw]; infer_instance

private def observe (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (d : ℝ)
    (p : 𝒰 × Vec q × Hy × Hw × Ha) : Mark q :=
  (M.Yof d p.2.1 p.1 p.2.2, M.Wof d p.2.1 p.1 p.2.2, p.2.1, M.Aof d p.2.1 p.1 p.2.2)

private theorem intD {d : ℝ} {f : 𝒰 × Vec q × Hy × Hw × Ha → ℝ} (hi : Integrable f (M.lawD d)) :
    (∫ p, f p ∂M.lawD d) = ∫ u, ∫ y, f (u,y) ∂M.lawDU d u ∂M.lawU d := by
  rw [dLaw] at hi ⊢
  rw [Measure.integral_compProd hi]; simp only [duApply]

private theorem wMeas (d : ℝ) (u : 𝒰) :
    Measurable (fun p : Vec q × Hy × Hw × Ha => M.Wof d p.1 u p.2) := by
  have ha : Measurable (fun p : Vec q × Hy × Hw × Ha => M.A d p.1 u p.2.2.2) :=
    (M.measurable_A d).comp (show Measurable (fun p : Vec q × Hy × Hw × Ha => (p.1,u,p.2.2.2)) by fun_prop)
  have hw (a) : Measurable (fun p : Vec q × Hy × Hw × Ha => M.W a d p.1 u p.2.2.1) :=
    (M.measurable_W a d).comp (show Measurable (fun p : Vec q × Hy × Hw × Ha => (p.1,u,p.2.2.1)) by fun_prop)
  convert Measurable.ite (measurableSet_eq_fun ha (measurable_const (a := (0:ℝ)))) (hw 0) (hw 1) using 1
  funext p
  unfold Model.Wof Model.Aof
  rcases M.A_binary d p.1 u p.2.2.2 with h | h <;> simp [h]
  exact fun _ => inferInstance

private theorem observedAE (hg : Generates M O) (d : ℝ) : AEMeasurable (observe M d) (M.lawD d) :=
  AEMeasurable.of_map_ne_zero (by
    rw [show (M.lawD d).map (observe M d) = O.obs d from (hg.2 d).symm]
    exact IsProbabilityMeasure.ne_zero _)

private theorem pushW (hg : Generates M O) (d : ℝ) :
    M.lawW_D d = (O.obs d).map (fun y => y.2.1) := by
  have he : O.obs d = (M.lawD d).map (observe M d) := hg.2 d
  rw [he, AEMeasurable.map_map_of_aemeasurable (by fun_prop) (observedAE hg d)]; rfl

private def rhs (O : Design q) (K : ℝ → ℝ) (s : Side) (a : ℝ) (b : Vec q) : Fin 2 ⊕ Fin q → ℝ :=
  Sum.elim (fun i => O.fSide s * kgam K s i.val 1 * a)
    (fun j => O.fSide s * kgam K s 0 1 * b j)

private theorem covProd (O : Design q) (s : Side) (hl : O.MeanLimits) (j : Fin q) (v : Vec q) :
    (O.covZW s *ᵥ v) j = (O.muZW0 s *ᵥ v) j - O.muZ0 s j * (O.muW0 s ⬝ᵥ v) := by
  have h (k : Fin q) : O.covZW s j k = O.muZW0 s j k - O.muZ0 s j * O.muW0 s k := by
    have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
    have hlim := (oneSide ((hl s).2.2.2.2.1 j k)).sub ((oneSide ((hl s).2.2.2.1 j)).mul (oneSide ((hl s).2.2.1 k)))
    exact hlim.limUnder_eq
  simp only [mulVec,dotProduct,h,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

private theorem psiActs (O : Design q) (K : ℝ → ℝ) (s : Side) (hl : O.MeanLimits)
    (a : ℝ) (v : Vec q) :
    O.Psi1 K s *ᵥ Sum.elim ![a - O.muW0 s ⬝ᵥ v,0] v =
      rhs O K s a (fun j => O.muZ0 s j * a + (O.covZW s *ᵥ v) j) := by
  ext i
  rcases i with i | i
  · simp only [mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Design.Psi1,Matrix.smul_apply,
      smul_eq_mul,fromBlocks_apply₁₁,fromBlocks_apply₁₂,Matrix.of_apply,vecMulVec_apply,
      Sum.elim_inl,Sum.elim_inr,Fin.val_zero,add_zero,Matrix.cons_val_zero,Matrix.cons_val_one,
      mul_zero,rhs,← Finset.mul_sum, mul_assoc]
    ring
  · rw [rhs,Sum.elim_inr,covProd O s hl]
    simp only [mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Design.Psi1,Matrix.smul_apply,
      smul_eq_mul,fromBlocks_apply₂₁,fromBlocks_apply₂₂,vecMulVec_apply,
      Sum.elim_inl,Sum.elim_inr,Fin.val_zero,add_zero,Matrix.cons_val_zero,Matrix.cons_val_one,
      mul_zero,Finset.mul_sum,mul_assoc]
    simp only [← Finset.mul_sum]
    ring

private theorem conditional (hz : M.IsPlaceboSupport ε Zε)
    (h2 : M.Assumption2 ε Zε) (s : Side) (t : ℝ) (ht : t ∈ sideInt s ε)
    (h : Vec q → ℝ) (hm : Measurable h) {C : ℝ} (hb : ∀ w, |h w| ≤ C) (u : 𝒰) :
    let d := M.dstar+t
    ∀ᵐ z ∂M.zGivenDU (d,u),
      (∫ η, M.Yof d z u η ∂M.noise (d,z,u)) = M.EY_DU d u ∧
      (∫ η, h (M.Wof d z u η) ∂M.noise (d,z,u)) = ∫ w, h w ∂M.lawW_DU d u := by
  let d := M.dstar+t
  have hd := inD ht M.dstar
  have hz' : ∀ᵐ z ∂M.zGivenDU (d,u), z ∈ Zε := hz.2 _ hd u
  obtain ⟨A,hA,hAe⟩ := h2.2.2.2.2.2
  let F := fun y : Hy × Ha => if A d y.2 = 0 then M.Yr 0 d u y.1 else M.Yr 1 d u y.1
  have hF : Measurable F := by
    have hm' (a : ℝ) : Measurable (fun y : Hy × Ha => M.Yr a d u y.1) :=
      (M.measurable_Yr a d).comp (show Measurable (fun y : Hy × Ha => (u,y.1)) by fun_prop)
    exact Measurable.ite (measurableSet_eq_fun ((hA d).comp measurable_snd) measurable_const) (hm' 0) (hm' 1)
  have hY (z) (hZ : z ∈ Zε) : M.Yof d z u =ᵐ[M.noise (d,z,u)] (fun η => F (η.1,η.2.2)) := by
    have hEq := h2.2.2.2.1 d hd z hZ u
    filter_upwards [hEq 0 (by simp), hEq 1 (by simp), hAe d hd z hZ u] with η h0 h1 ha
    unfold Model.Yof Model.Aof F
    rcases M.A_binary d z u η.2.2 with h | h <;> simp [← ha,h,h0,h1]
  have hy : M.EY_DU d u = ∫ p, F (p.2.1,p.2.2.2) ∂M.lawDU d u := by
    apply integral_congr_ae
    rw [duLaw]
    apply Measure.ae_compProd_of_ae_ae
    · have hmeas : Measurable (fun p : Vec q × Hy × Hw × Ha => M.Yof d p.1 u p.2) := by
        have ha : Measurable (fun p : Vec q × Hy × Hw × Ha => M.A d p.1 u p.2.2.2) :=
          (M.measurable_A d).comp (show Measurable (fun p : Vec q × Hy × Hw × Ha => (p.1,u,p.2.2.2)) by fun_prop)
        have hmeas' (a) : Measurable (fun p : Vec q × Hy × Hw × Ha => M.Y a d p.1 u p.2.1) :=
          (M.measurable_Y a d).comp (show Measurable (fun p : Vec q × Hy × Hw × Ha => (p.1,u,p.2.1)) by fun_prop)
        convert Measurable.ite (measurableSet_eq_fun ha (measurable_const (a := (0:ℝ)))) (hmeas' 0) (hmeas' 1) using 1
        funext p
        unfold Model.Yof Model.Aof
        rcases M.A_binary d p.1 u p.2.2.2 with h | h <;> simp [h]
        exact fun _ => inferInstance
      exact measurableSet_eq_fun hmeas (hF.comp (show Measurable (fun p : Vec q × Hy × Hw × Ha => (p.2.1,p.2.2.2)) by fun_prop))
    · filter_upwards [hz'] with z h using hY z h
  obtain ⟨ν,hν⟩ := h2.2.1
  obtain ⟨W,hW,hWe⟩ := h2.2.2.2.2.1
  have hmeas : Measurable (fun e => h (W u e)) := hm.comp (hW.comp measurable_prodMk_left)
  have hw (z) (hZ : z ∈ Zε) : (∫ η, h (M.Wof d z u η) ∂M.noise (d,z,u)) = ∫ e, h (W u e) ∂ν u := by
    rw [← hν d hd z hZ u,integral_map (by fun_prop) hmeas.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hWe d hd z hZ u 0 (by simp),hWe d hd z hZ u 1 (by simp)] with η h0 h1
    unfold Model.Wof Model.Aof
    rcases M.A_binary d z u η.2.2 with h | h <;> simp [h,h0,h1]
  have hw' : (∫ w, h w ∂M.lawW_DU d u) = ∫ e, h (W u e) ∂ν u := by
    have hmw := wMeas (M := M) d u
    have hi : Integrable (fun p : Vec q × Hy × Hw × Ha => h (M.Wof d p.1 u p.2)) (M.lawDU d u) :=
      (integrable_const C).mono' (hm.comp hmw).aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb _)
    rw [Model.lawW_DU,integral_map hmw.aemeasurable hm.aestronglyMeasurable]
    rw [duLaw] at hi ⊢
    rw [Measure.integral_compProd hi]
    apply Eq.trans _ (show (∫ _ : Vec q, (∫ e, h (W u e) ∂ν u) ∂M.zGivenDU (d,u)) = _ by simp)
    apply integral_congr_ae
    filter_upwards [hz'] with z hZ using hw z hZ
  filter_upwards [hz'] with z hZ
  refine ⟨?_, (hw z hZ).trans hw'.symm⟩
  rw [integral_congr_ae (hY z hZ),hy]
  have hj := h2.1 d hd z hZ u
  have heq := congrArg (fun μ => ∫ y : Hy × Ha, F y ∂μ) hj
  simp only [integral_map (by fun_prop : Measurable (fun η : Hy × Hw × Ha => (η.1,η.2.2))).aemeasurable
    hF.aestronglyMeasurable, integral_map (by fun_prop : Measurable (fun p : Vec q × Hy × Hw × Ha =>
      (p.2.1,p.2.2.2))).aemeasurable hF.aestronglyMeasurable] at heq
  exact heq

private theorem orth (hg : Generates M O) (hz : M.IsPlaceboSupport ε Zε)
    (h2 : M.Assumption2 ε Zε) (s : Side) (t : ℝ) (ht : t ∈ sideInt s ε)
    (h : Vec q → ℝ) (hm : Measurable h) {C : ℝ} (hb : ∀ w, |h w| ≤ C)
    (hbri : ∀ᵐ u ∂M.lawU (M.dstar+t), M.EY_DU (M.dstar+t) u = ∫ w, h w ∂M.lawW_DU (M.dstar+t) u)
    (a : ℝ) (v : Vec q) (he : ∀ᵐ w ∂M.lawW_D (M.dstar+t), h w = a + w ⬝ᵥ v)
    (r : Vec q → ℝ) (hr : Measurable r)
    (hi : Integrable (fun y : Mark q => (y.1 - (a + y.2.1 ⬝ᵥ v)) * r y.2.2.1) (O.obs (M.dstar+t))) :
    O.condE (fun y => (y.1 - (a + y.2.1 ⬝ᵥ v)) * r y.2.2.1) (M.dstar+t) = 0 := by
  let d := M.dstar+t
  let F := fun y : Mark q => (y.1 - h y.2.1) * r y.2.2.1
  have hf : Measurable F := by unfold F; fun_prop
  rw [pushW hg] at he
  have he' := ae_of_ae_map (show AEMeasurable (fun y : Mark q => y.2.1) (O.obs d) by fun_prop) he
  have heq : (fun y : Mark q => (y.1 - (a + y.2.1 ⬝ᵥ v)) * r y.2.2.1) =ᵐ[O.obs d] F := by
    filter_upwards [he'] with y hy; simp only [F,hy]
  have hi' : Integrable F (O.obs d) := hi.congr heq
  unfold Design.condE
  have hgen : O.obs d = (M.lawD d).map (observe M d) := hg.2 d
  rw [integral_congr_ae heq,hgen,integral_map (observedAE hg d) hf.aestronglyMeasurable]
  rw [hgen] at hi'
  have hif : Integrable (fun p => F (observe M d p)) (M.lawD d) := hi'.comp_aemeasurable (observedAE hg d)
  rw [intD (M := M) hif]
  rw [dLaw] at hif
  have hiau := ((Measure.integrable_compProd_iff hif.aestronglyMeasurable).mp hif).1
  suffices h0 : ∀ᵐ u ∂M.lawU d, (∫ p, F (observe M d (u,p)) ∂M.lawDU d u) = 0 by
    exact (integral_congr_ae h0).trans (integral_zero _ _)
  filter_upwards [hbri,hiau] with u hbridge hu
  change Integrable (fun p => F (observe M d (u,p))) (du M d u) at hu
  rw [duApply,duLaw] at hu
  rw [duLaw,Measure.integral_compProd hu]
  have hiaz := ((Measure.integrable_compProd_iff hu.aestronglyMeasurable).mp hu).1
  have hu' := conditional hz h2 s t ht h hm hb u
  refine Eq.trans ?_ (show (∫ _ : Vec q, (0:ℝ) ∂M.zGivenDU (d,u)) = 0 by simp)
  apply integral_congr_ae
  filter_upwards [hu',hiaz] with z hz' hzint
  change (∫ η, (M.Yof d z u η - h (M.Wof d z u η)) * r z ∂M.noise (d,z,u)) = 0
  by_cases hrz : r z = 0
  · simp [hrz]
  have hmW : Measurable (M.Wof d z u) := (wMeas (M := M) d u).comp measurable_prodMk_left
  have hwi : Integrable (fun η => h (M.Wof d z u η)) (M.noise (d,z,u)) :=
    (integrable_const C).mono' (hm.comp hmW).aestronglyMeasurable
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _)
  have hyi : Integrable (M.Yof d z u) (M.noise (d,z,u)) := by
    change Integrable (fun η => (M.Yof d z u η - h (M.Wof d z u η)) * r z) (M.noise (d,z,u)) at hzint
    refine ((hzint.mul_const (r z)⁻¹).add hwi).congr (Eventually.of_forall fun η => ?_)
    simp [mul_inv_cancel_right₀ hrz]
  rw [integral_mul_const,integral_sub hyi hwi,hz'.1,hz'.2,hbridge,sub_self,zero_mul]

private def cv (O : Design q) (t : ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  fun j k => O.muZW j k t - O.muZ j t * O.muW k t
private theorem invCov (O : Design q) (K : ℝ → ℝ) (s : Side) (hl : O.MeanLimits)
    (hinv : IsUnit (O.Psi1 K s).det) : ∀ᶠ t in sideFilter s, IsUnit (cv O t).det := by
  have hc : IsUnit (O.covZW s).det := by
    by_contra h
    rw [isUnit_iff_ne_zero,not_not] at h
    obtain ⟨v,hv,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have e := psiActs O K s hl 0 v
    rw [h0] at e
    have hn : rhs O K s 0 (fun j => O.muZ0 s j * 0 + (0 : Vec q) j) = 0 := by
      ext i; cases i <;> simp [rhs]
    rw [hn] at e
    have hz := Matrix.mulVec_injective_of_det_ne_zero hinv.ne_zero (e.trans (mulVec_zero _).symm)
    exact hv (funext fun j => congrFun hz (.inr j))
  have ht : Tendsto (cv O) (sideFilter s) (𝓝 (O.covZW s)) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
    have h := (oneSide ((hl s).2.2.2.2.1 j k)).sub ((oneSide ((hl s).2.2.2.1 j)).mul (oneSide ((hl s).2.2.1 k)))
    have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
    change Tendsto _ _ (𝓝 (sideLim s (fun t => O.muZW j k t - O.muZ j t*O.muW k t)))
    rw [sideLim,h.limUnder_eq]; exact h
  simp only [isUnit_iff_ne_zero]
  exact (continuous_id.matrix_det.continuousAt.tendsto.comp ht).eventually (isOpen_ne.mem_nhds hc.ne_zero)

private theorem forcedZero {t : ℝ} (hi : IsUnit (cv O t).det) (hd : O.dstar+t ∈ Dnbhd O.dstar ε)
    (hmi : O.MeansIntegrable ε) (a : ℝ) (v : Vec q)
    (he : ∫ y : Mark q, a - y.2.1 ⬝ᵥ v ∂O.obs (O.dstar+t) = 0)
    (hz : ∀ j : Fin q, ∫ y : Mark q, (a - y.2.1 ⬝ᵥ v) * y.2.2.1 j ∂O.obs (O.dstar+t) = 0) : v = 0 := by
  have hh := hmi _ hd
  have hw (k) := (hh.2.1 k).mul_const (v k)
  simp only [dotProduct] at he
  rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun k _ => hw k),
    integral_finsetSum _ (fun k _ => hw k)] at he
  simp only [integral_mul_const,integral_const,probReal_univ,one_smul] at he
  have ha : a = ∑ k, O.muW k t * v k := sub_eq_zero.mp he
  apply Matrix.mulVec_injective_of_det_ne_zero hi.ne_zero
  rw [mulVec_zero];ext j
  have h := hz j
  have hz' (k) := (hh.2.2.2.1 j k).mul_const (v k)
  have hid (y : Mark q) : (a - y.2.1 ⬝ᵥ v) * y.2.2.1 j =
      y.2.2.1 j*a - ∑ k, y.2.2.1 j*y.2.1 k*v k := by
    simp only [dotProduct,mul_assoc,← Finset.mul_sum]; ring
  simp only [hid] at h
  rw [integral_sub ((hh.2.2.1 j).mul_const _) (integrable_finsetSum _ fun k _ => hz' k),
    integral_finsetSum _ (fun k _ => hz' k)] at h
  simp only [integral_mul_const] at h
  have hl : O.muZ j t * a - ∑ k, O.muZW j k t * v k = 0 := h
  simp only [mulVec,dotProduct,cv,sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,← ha,Pi.zero_apply]
  linarith

private theorem nonconstantW {d : ℝ} (hi : IsUnit (cv O (d-O.dstar)).det) (hd : d ∈ Dnbhd O.dstar ε)
    (hmi : O.MeansIntegrable ε) (v : Vec q) (hv : v ≠ 0) (a : ℝ) :
    ¬ (∀ᵐ y : Mark q ∂O.obs d, y.2.1 ⬝ᵥ v = a) := by
  intro h
  apply hv
  apply forcedZero hi (by simpa using hd) hmi a
  · rw [add_sub_cancel]; exact (integral_congr_ae (h.mono fun y hy => sub_eq_zero.mpr hy.symm)).trans (integral_zero _ _)
  · intro j; rw [add_sub_cancel]; refine Eq.trans ?_ (show (∫ _ : Mark q, (0:ℝ) ∂O.obs d) = 0 by simp)
    exact integral_congr_ae (h.mono fun y hy => by simp [hy])

private theorem nonconstantY (hg : Generates M O) (hz : M.IsPlaceboSupport ε Zε)
    (h2 : M.Assumption2 ε Zε) (hmi : O.MeansIntegrable ε) (s : Side) (t : ℝ) (ht : t ∈ sideInt s ε)
    (hi : IsUnit (cv O t).det) (g : ℝ → ℝ) (v : Vec q)
    (hvar : AwayFromZero (O.sigma2Y g v) (sideInt s ε))
    (h : Vec q → ℝ) (hm : Measurable h) {C : ℝ} (hb : ∀ w, |h w| ≤ C)
    (hbri : ∀ᵐ u ∂M.lawU (M.dstar+t), M.EY_DU (M.dstar+t) u = ∫ w, h w ∂M.lawW_DU (M.dstar+t) u)
    (he : ∀ᵐ w ∂M.lawW_D (M.dstar+t), h w = g t + w ⬝ᵥ v) (a : ℝ) :
    ¬ (∀ᵐ y : Mark q ∂O.obs (O.dstar+t), y.1 = a) := by
  intro heq
  have hd := hmi _ (inD ht _)
  have hw (j) := (hd.2.1 j).mul_const (v j)
  have hw' := integrable_finsetSum Finset.univ fun j _ => hw j
  have hor := orth hg hz h2 s t ht _ hm hb hbri _ v he
    (fun _ => 1) measurable_const (by
      rw [← hg.1]; simp only [mul_one,dotProduct]; exact hd.1.sub ((integrable_const _).add hw'))
  rw [← hg.1] at hor
  simp only [mul_one,Design.condE] at hor
  have hmom : (∫ y : Mark q, a - g t - y.2.1 ⬝ᵥ v ∂O.obs (O.dstar+t)) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) hor
    filter_upwards [heq] with y hy; rw [hy]; ring
  have hv : v = 0 := by
    refine forcedZero hi (inD ht _) hmi _ _ hmom ?_
    intro j
    have hw (k) := (hd.2.2.2.1 j k).mul_const (v k)
    have hw' := integrable_finsetSum Finset.univ fun k _ => hw k
    have hzy := hd.2.2.2.2 j
    have hz' := (hd.2.2.1 j).mul_const (g t)
    have hid (y : Mark q) : (y.1 - (g t + y.2.1 ⬝ᵥ v)) * y.2.2.1 j =
        y.2.2.1 j*y.1 - (y.2.2.1 j*g t + ∑ k, y.2.2.1 j*y.2.1 k*v k) := by
      simp only [dotProduct,mul_assoc,← Finset.mul_sum]; ring
    have hor := orth hg hz h2 s t ht _ hm hb hbri _ v he
      (fun z => z j) (by fun_prop) (by rw [← hg.1]; simp only [hid]; exact hzy.sub (hz'.add hw'))
    rw [← hg.1] at hor
    refine Eq.trans (integral_congr_ae ?_) hor
    filter_upwards [heq] with y hy; rw [hy]; ring
  subst v
  simp at hmom
  obtain ⟨c,hc,hc'⟩ := hvar
  apply hc.not_ge
  refine (hc' t ht).trans_eq ?_
  rw [Design.sigma2Y,Design.condE]
  refine Eq.trans ?_ (show (∫ _ : Mark q, (0:ℝ) ∂O.obs (O.dstar+t)) = 0 by simp)
  exact integral_congr_ae (heq.mono fun y hy => by simp [Design.epsY,hy,hmom])

private theorem variation {ch cb : ℝ} {g : Side → ℝ → ℝ} {γ : Side → Vec q}
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (s : Side) {t : ℝ} (ht : t ∈ sideInt s ε)
    (hi : IsUnit (cv O t).det) (a : ℝ) : ¬ (∀ᵐ y : Mark q ∂O.obs (O.dstar+t), y.1 = a) := by
  obtain ⟨hp,hm,hbp,hbm,heq⟩ := hc.a5
  have hvar := (hc.a7.2.1 s).1.2
  cases s with
  | plus =>
    have hd : M.dstar+t ∈ Dplus M.dstar ε := ⟨lt_add_of_pos_right _ ht.1,add_lt_add_right ht.2 _⟩
    obtain ⟨C,hC⟩ := hbp.2.1
    exact nonconstantY hc.gen hc.support hc.a2 hc.meansIntegrable _ t ht hi _ _ hvar _
      (hbp.1.comp measurable_prodMk_left) (hC t ht) (by simpa using hbp.2.2 _ hd) (by simpa using heq.1 _ hd) a
  | minus =>
    have hd : M.dstar+t ∈ Dminus M.dstar ε := ⟨by rw [sub_eq_add_neg]; exact add_lt_add_right ht.1 _,add_lt_of_neg_right _ ht.2⟩
    obtain ⟨C,hC⟩ := hbm.2.1
    exact nonconstantY hc.gen hc.support hc.a2 hc.meansIntegrable _ t ht hi _ _ hvar _
      (hbm.1.comp measurable_prodMk_left) (hC t ht) (by simpa using hbm.2.2 _ hd) (by simpa using heq.2 _ hd) a
end Structural

namespace RareFits
open scoped Classical

local instance : Finite Side := Finite.of_surjective (fun b : Bool => if b then Side.plus else Side.minus)
  (by intro s;cases s;exact ⟨true,rfl⟩;exact ⟨false,rfl⟩)

private abbrev J (q : ℕ) := Fin 2 ⊕ Fin q
private abbrev DataPt (q : ℕ) := Matrix (J q) (J q) ℝ × (J q → ℝ)
local instance matrixMeas {ι : Type} : MeasurableSpace (Matrix ι ι ℝ) :=
  inferInstanceAs (MeasurableSpace (ι → ι → ℝ))
local instance matrixBorel {ι : Type} [Fintype ι] : BorelSpace (Matrix ι ι ℝ) :=
  inferInstanceAs (BorelSpace (ι → ι → ℝ))
local instance matrixMetric {ι : Type} [Fintype ι] : MetricSpace (Matrix ι ι ℝ) :=
  inferInstanceAs (MetricSpace (ι → ι → ℝ))
local instance matrixCountable {ι : Type} [Fintype ι] : SecondCountableTopology (Matrix ι ι ℝ) :=
  inferInstanceAs (SecondCountableTopology (ι → ι → ℝ))

private theorem outerApply {ι : Type} [Fintype ι] (u v x : ι → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  rw [vecMulVec_mulVec];ext i;simp only [Pi.smul_apply,op_smul_eq_mul,smul_eq_mul,mul_comm]
private theorem fstN (m : ℕ) (b : DataPt q) : (m • b).1 = m • b.1 := rfl
private theorem sndN (m : ℕ) (b : DataPt q) : (m • b).2 = m • b.2 := rfl
private theorem fstR (c : ℝ) (b : DataPt q) : (c • b).1 = c • b.1 := rfl
private theorem sndR (c : ℝ) (b : DataPt q) : (c • b).2 = c • b.2 := rfl

private def solve (b : DataPt q) := b.1⁻¹ *ᵥ b.2
private def slope (b : DataPt q) : Vec q := fun i => solve b (.inr i)
private def embed (a : Fin 2 → ℝ) : J q → ℝ := Sum.elim a 0
private def line (b : DataPt q) (a : Fin 2 → ℝ) := b.1 *ᵥ embed a
private def validFit (b : DataPt q) : Prop := IsUnit b.1.det → slope b = 0
private def feature (T : Tuning) (o : Obs q) : DataPt q :=
  let u := Sum.elim (T.R1 o) o.Z
  let v := Sum.elim (T.R1 o) o.W
  let w := T.wt Side.minus T.h o
  (w • vecMulVec u v, (w*o.Y) • u)

private theorem embed_sub (a b : Fin 2 → ℝ) : embed (q:=q) (a-b) = embed a - embed b := by
  funext i; cases i <;> simp [embed]
private theorem embed_smul (a : Fin 2 → ℝ) (c : ℝ) : embed (q:=q) (c • a) = c • embed a := by
  funext i; cases i <;> simp [embed]
private theorem line_sub (B : DataPt q) (a b : Fin 2 → ℝ) : line B (a-b) = line B a - line B b := by
  rw [line,embed_sub,mulVec_sub]; rfl
private theorem line_inj {B : DataPt q} (hi : IsUnit B.1.det) : Function.Injective (line B) := by
  intro a b hab
  have he := Matrix.mulVec_injective_of_det_ne_zero hi.ne_zero hab
  exact funext fun i => congrFun he (.inl i)
private theorem linearFit {B : DataPt q} (hi : IsUnit B.1.det) (hv : validFit B) :
    ∃ a, line B a = B.2 := by
  refine ⟨fun i => solve B (.inl i),?_⟩
  have he : embed (q:=q) (fun i => solve B (.inl i)) = solve B := by
    funext i
    rcases i with i|i
    · rfl
    · exact (congrFun (hv hi) i).symm
  rw [line,he,solve,mulVec_mulVec,mul_nonsing_inv _ hi,one_mulVec]

private theorem singularShift (B : DataPt q) (hi : IsUnit B.1.det) (u v : J q → ℝ) (c : ℝ)
    (hs : ¬IsUnit (B.1 + c • vecMulVec u v).det) : c * (v ⬝ᵥ (B.1⁻¹ *ᵥ u)) = -1 := by
  rw [isUnit_iff_ne_zero,not_not] at hs
  obtain ⟨x,hx,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  rw [add_mulVec,smul_mulVec,outerApply] at h
  let a := v ⬝ᵥ x
  have hx' : x = -(c*a) • (B.1⁻¹ *ᵥ u) := by
    apply Matrix.mulVec_injective_of_det_ne_zero hi.ne_zero
    rw [mulVec_smul,mulVec_mulVec,mul_nonsing_inv _ hi,one_mulVec,neg_smul,mul_smul]
    exact eq_neg_of_add_eq_zero_left h
  have ha : a ≠ 0 := by intro h0; rw [h0,mul_zero,neg_zero,zero_smul] at hx'; contradiction
  have ht := congrArg (fun v' => v ⬝ᵥ v') hx'
  change a = v ⬝ᵥ _ at ht
  rw [dotProduct_smul,smul_eq_mul] at ht
  apply mul_right_cancel₀ ha
  linear_combination ht

private theorem choiceStep {B : DataPt q} (hi : IsUnit B.1.det) (T : Tuning) (o : Obs q) :
    ∃ m : ℕ, (m = 1 ∨ m = 2) ∧ IsUnit (B + m • feature T o).1.det := by
  by_cases h : IsUnit (B + feature T o).1.det
  · exact ⟨1,Or.inl rfl,by rw [one_smul];exact h⟩
  refine ⟨2,Or.inr rfl,?_⟩
  by_contra hbad
  let u := Sum.elim (T.R1 o) o.Z
  let v := Sum.elim (T.R1 o) o.W
  let w := T.wt Side.minus T.h o
  have h1 := singularShift B hi u v w h
  have h2 := singularShift B hi u v (2*w) (by
    rw [mul_smul,two_smul];rw [two_smul] at hbad; exact hbad)
  linarith

private theorem updateEq (B : DataPt q) (T : Tuning) (o : Obs q) (m : ℕ) (a : Fin 2 → ℝ) :
    line (B + m • feature T o) a = line B a +
      ((m:ℝ)*T.wt Side.minus T.h o * (T.R1 o ⬝ᵥ a)) • Sum.elim (T.R1 o) o.Z := by
  simp only [line,Prod.fst_add,fstN,feature,add_mulVec,smul_mulVec,outerApply,
    embed,sumElim_dotProduct_sumElim,dotProduct_zero,add_zero]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [nsmul_eq_mul];ring

private theorem forceLine {B : DataPt q} (hi : IsUnit B.1.det) (T : Tuning) (o : Obs q)
    (hw : T.wt Side.minus T.h o ≠ 0) (a : Fin 2 → ℝ) (ha : line B a = B.2)
    (hy : o.Y ≠ T.R1 o ⬝ᵥ a) (hv : ∀ m : ℕ, m = 1 ∨ m = 2 → validFit (B + m • feature T o)) :
    ∃ b, line B b = Sum.elim (T.R1 o) o.Z := by
  obtain ⟨m,hm,hi'⟩ := choiceStep hi T o
  obtain ⟨b,hb⟩ := linearFit hi' (hv m hm)
  let c := (m:ℝ) * T.wt Side.minus T.h o * (o.Y - T.R1 o ⬝ᵥ b)
  have he : line B (b-a) = c • Sum.elim (T.R1 o) o.Z := by
    rw [line_sub,ha]
    rw [updateEq] at hb
    ext i
    have h := congrFun hb i
    simp only [Prod.snd_add,sndN,feature,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at h ⊢
    simp only [nsmul_eq_mul] at h
    unfold c
    linear_combination h
  have hc : c ≠ 0 := by
    intro hc
    rw [hc,zero_smul] at he
    have hba : b = a := line_inj hi (sub_eq_zero.mp ((line_sub B b a).symm.trans he))
    subst b
    have hm' : (m:ℝ) ≠ 0 := by rcases hm with rfl|rfl <;> norm_num
    exact mul_ne_zero (mul_ne_zero hm' hw) (sub_ne_zero.mpr hy) hc
  refine ⟨c⁻¹ • (b-a),?_⟩
  rw [line,embed_smul,mulVec_smul,← line,he,inv_smul_smul₀ hc]

private theorem perturbPair (B : DataPt q) (hi : IsUnit B.1.det) (hv : validFit B)
    (T : Tuning) (a : Fin 2 → ℝ) (ha : line B a = B.2)
    (o : Obs q) (ho : T.wt Side.minus T.h o ≠ 0) (hy : o.Y ≠ T.R1 o ⬝ᵥ a)
    (h1 : ∀ m : ℕ, m = 1 ∨ m = 2 → validFit (B + m • feature T o))
    (hex : ∀ b : Fin 2 → ℝ, b ≠ 0 → ∃ o' : Obs q,
      T.wt Side.minus T.h o' ≠ 0 ∧ T.R1 o' ⬝ᵥ b ≠ 0 ∧ (∀ b', line B b' ≠ Sum.elim (T.R1 o') o'.Z) ∧
      (∀ l : ℕ, l = 1 ∨ l = 2 → validFit (B + l • feature T o')) ∧
      (∀ l m : ℕ, l = 1 ∨ l = 2 → m = 1 ∨ m = 2 → validFit (B + l • feature T o' + m • feature T o))) : False := by
  obtain ⟨b,hb⟩ := forceLine hi T o ho a ha hy h1
  have hb0 : b ≠ 0 := by
    intro hz; rw [hz] at hb
    have h := congrFun hb (Sum.inl 0)
    have e : embed (q := q) 0 = 0 := by funext i; cases i <;> rfl
    simp [line,e,Tuning.R1] at h
  obtain ⟨o',ho',hr,hz,h2,h3⟩ := hex b hb0
  have hy' : o'.Y = T.R1 o' ⬝ᵥ a := by
    by_contra h
    obtain ⟨c,hc⟩ := forceLine hi T o' ho' a ha h h2
    exact hz _ hc
  obtain ⟨l,hl,hi'⟩ := choiceStep hi T o'
  have ha' : line (B + l • feature T o') a = (B + l • feature T o').2 := by
    rw [updateEq,ha]
    ext i; simp only [Prod.snd_add,sndN,feature,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hy']
    simp only [nsmul_eq_mul];ring
  obtain ⟨c,hc⟩ := forceLine hi' T o ho a ha' hy (h3 l · hl ·)
  rw [updateEq,← hb] at hc
  let d := (l:ℝ)*T.wt Side.minus T.h o' * (T.R1 o' ⬝ᵥ c)
  by_cases hd : d = 0
  · change line B c + d • _ = _ at hc
    rw [hd,zero_smul,add_zero] at hc
    have hcb := line_inj hi hc
    have hl0 : (l:ℝ) ≠ 0 := by rcases hl with rfl|rfl <;> norm_num
    exact mul_ne_zero (mul_ne_zero hl0 ho') (hcb.symm ▸ hr) hd
  apply hz (d⁻¹ • (b-c))
  rw [line,embed_smul,mulVec_smul,← line,line_sub,← hc,add_sub_cancel_left,inv_smul_smul₀ hd]

private def inside (T : Tuning) (d : ℝ) := d > T.dstar ∧ T.K (|d-T.dstar|/T.h) ≠ 0
private def active (T : Tuning) := {d | inside T d}
private theorem measActive {T : Tuning} (hk : Assumption8 T.K) : MeasurableSet (active T) := by
  have h := hk.2.2.2.2.2
  exact measurableSet_Ioi.inter (measurableSet_eq_fun (h.comp (show Measurable (fun d => |d-T.dstar|/T.h) by fun_prop)) measurable_const).compl

private theorem measWt {T : Tuning} (hk : Assumption8 T.K) (s : Side) : Measurable (T.wt (q:=q) s T.h) := by
  have e : T.wt (q:=q) s T.h = fun o => wt T.K s T.dstar T.h 0 o.D := by
    funext o; rw [wt,pow_zero,mul_one];rfl
  rw [e]; exact (wtMeas hk _ _ _ _).comp measurable_fst

private theorem measFeature {T : Tuning} (hk : Assumption8 T.K) : Measurable (feature (q:=q) T) := by
  have h := measWt (q:=q) hk Side.minus
  have hr (i : Fin 2) : Measurable (fun o : Obs q => T.R1 o i) := by
    fin_cases i <;> simp [Tuning.R1,Obs.D] <;> fun_prop
  have hu (i : J q) : Measurable (fun o : Obs q => Sum.elim (T.R1 o) o.Z i) := by
    cases i <;> simp [Obs.Z] <;> fun_prop
  have hv (i : J q) : Measurable (fun o : Obs q => Sum.elim (T.R1 o) o.W i) := by
    cases i <;> simp [Obs.W] <;> fun_prop
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => (h.mul ((hu i).mul (hv j)))
  · exact measurable_pi_lambda _ fun i => ((h.mul measurable_snd.fst).mul (hu i))

private theorem solveMeas : Measurable (solve (q := q)) := by
  have h : Measurable (fun b : DataPt q => b.1⁻¹) := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv']
    exact continuous_fst.matrix_det.measurable.inv.smul continuous_fst.matrix_adjugate.measurable
  exact (continuous_fst.matrix_mulVec continuous_snd).measurable.comp (h.prodMk measurable_snd)

private theorem slopeCont {B : DataPt q} (hi : IsUnit B.1.det) : ContinuousAt slope B := by
  have h := (continuousAt_matrix_inv B.1 (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hi.ne_zero)).comp (continuous_fst.continuousAt (x:=B))
  have hs : ContinuousAt solve B := continuous_fst.matrix_mulVec continuous_snd |>.continuousAt.comp
    (h.prodMk_nhds continuous_snd.continuousAt)
  exact continuousAt_pi.mpr fun i => (continuous_apply _).continuousAt.comp hs

open Metric
private theorem pole {S : Set ℝ} (hS : MeasurableSet S) {d : ℝ}
    (hd : Tendsto (fun r => volume (S ∩ closedBall d r) / volume (closedBall d r)) (𝓝[>] 0) (𝓝 1))
    (F : ℝ → ℝ) (hF : Integrable F) (hp : 0 ≤ F) (c : ℝ) (hc : 0 < c)
    (hl : ∀ᶠ x in 𝓝 d, x ∈ S → x ≠ d → c ≤ F x * |x-d|) : False := by
  have hs : Tendsto (fun r => volume (closedBall d r)) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      (tendsto_id (α:=ℝ) (x:=𝓝 0))).const_mul 2)
    simpa [Real.volume_closedBall] using h
  have hzero := hF.tendsto_setIntegral_nhds_zero (s:=fun r => closedBall d r) hs
  have he := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hd
  rw [ENNReal.toReal_one] at he
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp hl
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 R := Ioo_mem_nhdsGT hR
  obtain ⟨r,hr,hratio,hsmall⟩ := (hh.and
    ((he.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))).and (hzero.eventually (gt_mem_nhds hc)))).exists
  have hr0 := hr.1
  change 1/2 < (volume _ / volume _).toReal at hratio
  rw [ENNReal.toReal_div,Real.volume_closedBall,ENNReal.toReal_ofReal (by positivity)] at hratio
  have hm : r < volume.real (S ∩ closedBall d r) := by
    rw [lt_div_iff₀ (by positivity)] at hratio
    rw [measureReal_def];linarith
  have hm' : volume (S ∩ closedBall d r) < ⊤ := (measure_mono inter_subset_right).trans_lt (by rw [Real.volume_closedBall]; finiteness)
  have hbound : (∫ _ in S ∩ closedBall d r, c/r) ≤ ∫ x in closedBall d r, F x := by
    refine le_trans (setIntegral_mono_on_ae (integrableOn_const hm'.ne) hF.integrableOn (hS.inter isClosed_closedBall.measurableSet) ?_)
      (setIntegral_mono_set hF.integrableOn (Eventually.of_forall hp) (Eventually.of_forall fun _ h => h.2))
    filter_upwards [(volume : Measure ℝ).ae_ne d] with x hx hx'
    have hxr : |x-d| ≤ r := by simpa [mem_closedBall,Real.dist_eq] using hx'.2
    have h := hsub (show x ∈ ball d R by rw [mem_ball,Real.dist_eq]; exact hxr.trans_lt hr.2) hx'.1 hx
    exact (div_le_iff₀ hr0).mpr (h.trans (mul_le_mul_of_nonneg_left hxr (hp _)))
  rw [setIntegral_const,smul_eq_mul] at hbound
  have hlt : c < volume.real (S ∩ closedBall d r) * (c/r) := by
    rw [← mul_div_assoc,lt_div_iff₀ hr0]; nlinarith
  exact hsmall.not_ge (hlt.le.trans hbound)

private def pair (T : Tuning) (f : Mark q → ℝ) (a : ℝ) (o o' : Obs q) :=
  if o.D ∈ active T ∧ o'.D ∈ active T ∧ o.D ≠ o'.D then
    ((o'.D - T.dstar)*f o.2 - (o.D-T.dstar)*f o'.2)/(o'.D-o.D) - a else 0

private theorem pairImpossible {T : Tuning} (hk : Assumption8 T.K) (h7 : O.Assumption7c ε)
    (ho : active T ⊆ Dnbhd O.dstar ε) (hpos : O.lawD (active T) ≠ 0)
    (f : Mark q → ℝ) (a : ℝ) (h : ∀ᵐ o ∂O.law, Integrable (pair T f a o) O.law)
    (hv : ∀ d ∈ active T, ∀ b, ¬ (∀ᵐ y ∂O.obs d, f y = b)) : False := by
  let := lawD_prob O
  have hS := measActive hk
  have hd := Measure.ae_ae_of_ae_compProd (μ := O.lawD) (κ:=O.obs) h
  have hden := (ae_restrict_iff' hS).mp (Besicovitch.ae_tendsto_measure_inter_div volume (active T))
  have hden' := (withDensity_absolutelyContinuous volume (fun d => ENNReal.ofReal (O.fD d))).ae_le hden
  haveI : NeZero (O.lawD.restrict (active T)) := ⟨by simpa using hpos⟩
  obtain ⟨d,hdS,hd',hd''⟩ := ((ae_restrict_mem (μ:=O.lawD) hS).and (ae_restrict_of_ae (hd.and hden'))).exists
  obtain ⟨y₁,h₁⟩ := hd'.exists
  obtain ⟨y₂,h₂,hne⟩ := (show ∃ y₂, Integrable (pair T f a (d,y₂)) O.law ∧ f y₂ ≠ f y₁ by
    by_contra! hnone
    exact hv d hdS (f y₁) (hd'.mono fun y hy => hnone y hy))
  let G := fun x : ℝ => if x ∈ active T ∧ d ≠ x then (x-T.dstar)*(f y₂-f y₁)/(x-d) else 0
  have hi : Integrable (fun o : Obs q => G o.1) O.law := by
    refine (h₂.sub h₁).congr (Eventually.of_forall fun o => ?_)
    simp only [Pi.sub_apply,pair,Obs.D,G,hdS,true_and]
    split <;> ring
  have hG := ((Measure.integrable_compProd_iff (μ:=O.lawD) (κ:=O.obs) hi.aestronglyMeasurable).mp hi).2
  have hi' : Integrable (fun x => |G x|) O.lawD := by simpa using hG
  rw [Design.lawD,integrable_withDensity_iff_integrable_smul' O.fD_measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi'
  simp only [ENNReal.toReal_ofReal (O.fD_nonneg _),smul_eq_mul] at hi'
  let c := O.fD d * |(d-T.dstar) * (f y₂-f y₁)|
  have hs : T.dstar < d := hdS.1
  have hp : 0 < O.fD d := (O.fD_nonneg _).lt_of_ne (h7.2.2 d (ho hdS)).symm
  have hc : 0 < c := by unfold c; exact mul_pos hp (abs_pos.mpr (mul_ne_zero (sub_pos.mpr hs).ne' (sub_ne_zero.mpr hne)))
  refine pole hS (hd'' hdS) _ hi' (fun x => mul_nonneg (O.fD_nonneg _) (abs_nonneg _)) (c/2) (half_pos hc) ?_
  have hd0 := h7.2.1.continuousAt ((isOpen_Ioo.union isOpen_Ioo).mem_nhds (ho hdS))
  have hl : ContinuousAt (fun x => O.fD x * |(x - T.dstar) * (f y₂-f y₁)|) d :=
    hd0.mul (((continuousAt_id.sub continuousAt_const).mul continuousAt_const).abs)
  filter_upwards [hl.eventually (lt_mem_nhds (half_lt_self hc))] with x hx hxs hxd
  unfold G
  rw [if_pos ⟨hxs,Ne.symm hxd⟩,abs_div,mul_assoc,div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hxd))]
  exact le_of_lt hx

private abbrev Sample (q n : ℕ) := Fin n → Obs q
private def sampleLaw (O : Design q) (n : ℕ) := Measure.pi (fun _ : Fin n => O.law)
private theorem sampleMap (hX : IsIIDSample P X O) (n : ℕ) :
    Measure.map (fun ω (i : Fin n) => X i.val ω) P = sampleLaw O n := by
  have h := hX.2.2.2.precomp (show Function.Injective (fun i : Fin n => i.val) from Fin.val_injective)
  have hd := h.map_fun_eq_pi_map (fun i : Fin n => (hX.2.1 i.val).aemeasurable)
  simpa only [hX.2.2.1,sampleLaw] using hd
private def interpolate (T : Tuning) (d e y z : ℝ) : Fin 2 → ℝ :=
  ![((e-T.dstar)*y-(d-T.dstar)*z)/(e-d),T.h*(z-y)/(e-d)]
private theorem interp {T : Tuning} (hp : 0 < T.h) {o o' : Obs q} (hd : o.D ≠ o'.D) (y z : ℝ) :
    let a := interpolate T o.D o'.D y z
    T.R1 o ⬝ᵥ a = y ∧ T.R1 o' ⬝ᵥ a = z := by
  have hn := sub_ne_zero.mpr hd.symm
  simp [interpolate,Tuning.R1,dotProduct,Fin.sum_univ_two]
  constructor <;> field_simp <;> ring

private theorem twoUnique {T : Tuning} (hp : 0 < T.h) {o o' : Obs q} (hd : o.D ≠ o'.D)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (b : Fin 2 → ℝ)
    (h : u • ((T.R1 o ⬝ᵥ b) • T.R1 o) + v • ((T.R1 o' ⬝ᵥ b) • T.R1 o') = 0) : b = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  let a := T.R1 o ⬝ᵥ b
  let c := T.R1 o' ⬝ᵥ b
  change u * (a * 1) + v * (c * 1) = 0 at h0
  change u * (a * ((o.D-T.dstar)/T.h)) + v * (c * ((o'.D-T.dstar)/T.h)) = 0 at h1
  have hn := sub_ne_zero.mpr hd
  field_simp at h1
  have ha : a = 0 := by
    apply (mul_eq_zero.mp (show (u*(o.D-o'.D))*a = 0 by linear_combination h1 - (o'.D-T.dstar)*h0)).resolve_left
    exact mul_ne_zero hu.ne' hn
  have hc : c = 0 := by rw [ha] at h0; simpa [hv.ne'] using h0
  unfold a at ha; unfold c at hc
  simp [Tuning.R1,dotProduct,Fin.sum_univ_two] at ha hc
  field_simp at ha hc
  have hb : b 1 = 0 := (mul_eq_zero.mp (show (o.D-o'.D)*b 1 = 0 by linear_combination ha - hc)).resolve_left hn
  have hc0 : b 0 = 0 := by rw [hb] at ha; simpa [hp.ne'] using ha
  funext i;fin_cases i <;> simp [hc0,hb]

private theorem wtPos {T : Tuning} (hp : 0 < T.h) (hk : Assumption8 T.K)
    {o : Obs q} (h : o.D ∈ active T) : 0 < T.wt Side.plus T.h o := by
  rw [Tuning.wt,Tuning.sideInd,if_pos h.1.le,mul_one]
  exact mul_pos (inv_pos.mpr hp) ((hk.1 _).lt_of_ne h.2.symm)

private theorem sumTwo {E : Type} [AddCommMonoid E] {n : ℕ} {x : ℕ → Obs q} (o o' : Obs q) (r : Sample q n)
    (h0 : x 0 = o) (h1 : x 1 = o') (hr : ∀ i : Fin n, x (i.val+2) = r i)
    (f : Obs q → E) : (∑ i ∈ Finset.range (n+2), f (x i)) = f o + f o' + ∑ i, f (r i) := by
  rw [← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,h0,h1,show (0:ℕ)+1 = 1 from rfl,show ∀ i : Fin n, x (i.val+1+1) = r i from hr]
  rw [add_assoc]

section PairAlgebra
variable {T : Tuning} {n : ℕ} {x : ℕ → Obs q} {o o' : Obs q} {r : Sample q n}
    (hp : 0 < T.h) (hk : Assumption8 T.K)
    (h0 : x 0 = o) (h1 : x 1 = o') (hr : ∀ i : Fin n, x (i.val+2) = r i)
    (hout : ∀ i, T.wt Side.plus T.h (r i) = 0)
    (ha : o.D ∈ active T) (hb : o'.D ∈ active T) (hd : o.D ≠ o'.D)
include hp hk h0 h1 hr hout ha hb hd

private theorem llPair (f : Obs q → ℝ) : T.llCoef Side.plus x (n+2) f = interpolate T o.D o'.D (f o) (f o') := by
  let A := T.GammaHat1 Side.plus x (n+2)
  have he (b : Fin 2 → ℝ) : A *ᵥ b =
      ((↑(n+2):ℝ)⁻¹) • (T.wt Side.plus T.h o • ((T.R1 o ⬝ᵥ b) • T.R1 o) +
        T.wt Side.plus T.h o' • ((T.R1 o' ⬝ᵥ b) • T.R1 o')) := by
    unfold A Tuning.GammaHat1 Tuning.avg
    rw [sumTwo o o' r h0 h1 hr (fun p => T.wt Side.plus T.h p • vecMulVec (T.R1 p) (T.R1 p))]
    simp only [hout,zero_smul,Finset.sum_const_zero,add_zero,smul_mulVec,add_mulVec,outerApply]
  have hi : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h
    obtain ⟨b,hb',he'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    rw [he,smul_eq_zero] at he'
    exact hb' (twoUnique hp hd (wtPos hp hk ha) (wtPos hp hk hb) b (he'.resolve_left (by positivity)))
  let b := interpolate T o.D o'.D (f o) (f o')
  have ht := interp hp hd (f o) (f o')
  have hfit : (Tuning.avg (n+2) fun i => (T.wt Side.plus T.h (x i) * f (x i)) • T.R1 (x i)) = A *ᵥ b := by
    rw [Tuning.avg,sumTwo o o' r h0 h1 hr (fun p => (T.wt Side.plus T.h p * f p) • T.R1 p),he]
    simp [hout,b,ht.1,ht.2,mul_smul]
  rw [Tuning.llCoef,hfit]
  change A⁻¹ *ᵥ (A *ᵥ b) = b
  rw [mulVec_mulVec,nonsing_inv_mul _ hi,one_mulVec]

private theorem plusPair : T.alphaHat0 Side.plus x (n+2) + T.betaHatW0 Side.plus x (n+2) ⬝ᵥ T.gammaHat Side.plus x (n+2) =
    if q = 0 then interpolate T o.D o'.D o.Y o'.Y 0 else 0 := by
  let A := T.PsiHat1 Side.plus x (n+2)
  let u := fun p : Obs q => Sum.elim (T.R1 p) p.Z
  let v := fun p : Obs q => Sum.elim (T.R1 p) p.W
  have he (b : J q → ℝ) : A *ᵥ b = ((↑(n+2):ℝ)⁻¹) •
      (T.wt Side.plus T.h o • ((v o ⬝ᵥ b) • u o) + T.wt Side.plus T.h o' • ((v o' ⬝ᵥ b) • u o')) := by
    unfold A Tuning.PsiHat1 Tuning.avg
    rw [sumTwo o o' r h0 h1 hr (fun p => T.wt Side.plus T.h p • vecMulVec (u p) (v p))]
    simp only [hout,zero_smul,Finset.sum_const_zero,add_zero,smul_mulVec,add_mulVec,outerApply]
  by_cases hq : q = 0
  · subst q
    have hi : IsUnit A.det := by
      rw [isUnit_iff_ne_zero]; intro hz
      obtain ⟨b,hne,he'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
      rw [he,smul_eq_zero] at he'
      let b' := fun i => b (Sum.inl i)
      have hdot (p) : v p ⬝ᵥ b = T.R1 p ⬝ᵥ b' := by simp [v,dotProduct,Fintype.sum_sum_type,b']
      have h0' := he'.resolve_left (by positivity)
      rw [hdot,hdot] at h0'
      have hb' := twoUnique hp hd (wtPos hp hk ha) (wtPos hp hk hb) b' (by
        funext i; exact congrFun h0' (.inl i))
      apply hne; funext i;rcases i with i|i
      · exact congrFun hb' i
      · exact Fin.elim0 i
    let b := embed (q:=0) (interpolate T o.D o'.D o.Y o'.Y)
    have ht := interp hp hd o.Y o'.Y
    have hfit : (Tuning.avg (n+2) fun i => (T.wt Side.plus T.h (x i) * (x i).Y) • u (x i)) = A *ᵥ b := by
      rw [Tuning.avg,sumTwo o o' r h0 h1 hr (fun p => (T.wt Side.plus T.h p * p.Y) • u p),he]
      simp [hout,b,embed,v,sumElim_dotProduct_sumElim,ht.1,ht.2,mul_smul]
    have hnu : T.nuHat Side.plus x (n+2) = b := by
      change A⁻¹ *ᵥ _ = _
      rw [hfit,mulVec_mulVec,nonsing_inv_mul _ hi,one_mulVec]
    simp [Tuning.alphaHat0,hnu,b,embed,dotProduct]
  · let j : Fin q := ⟨0,Nat.pos_of_ne_zero hq⟩
    let b := Sum.elim (interpolate T o.D o'.D (o.W j) (o'.W j)) (Pi.single j (-1))
    have ht := interp hp hd (o.W j) (o'.W j)
    have hs : ¬ IsUnit A.det := by
      rw [isUnit_iff_ne_zero,not_not]
      refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨b,?_,?_⟩
      · intro hz; have h := congrFun hz (.inr j); simp [b] at h
      · rw [he];simp [b,v,sumElim_dotProduct_sumElim,ht.1,ht.2,dotProduct_single]
    have hnu : T.nuHat Side.plus x (n+2) = 0 := by
      rw [Tuning.nuHat,nonsing_inv_apply_not_isUnit _ hs,zero_mulVec]
    simp [Tuning.alphaHat0,Tuning.gammaHat,hnu,hq,dotProduct]

end PairAlgebra

private def scaled {n : ℕ} (T : Tuning) (r : Sample q n) : DataPt q :=
  ((↑(n+2):ℝ)⁻¹) • ∑ i, feature T (r i)
private def pairOutcome (v : Vec q) (y : Mark q) := (if q = 0 then y.1 else 0) - y.2.1 ⬝ᵥ v
private def allowed (T : Tuning) (q : ℕ) : Set (Obs q) := {o | T.wt Side.plus T.h o = 0}
private theorem allowedMeas {T : Tuning} (hk : Assumption8 T.K) : MeasurableSet (allowed T q) :=
  measurableSet_eq_fun (measWt hk Side.plus) measurable_const
private def testPair (T : Tuning) {n : ℕ} (z : Obs q × Obs q × Sample q n) : ℝ :=
  if z.2.2 ∈ univ.pi (fun _ => allowed T q) then
    pair T (pairOutcome (slope (scaled T z.2.2))) (solve (scaled T z.2.2) (.inl 0)) z.1 z.2.1 else 0

set_option maxHeartbeats 800000 in
private theorem measTest {T : Tuning} (hk : Assumption8 T.K) (n : ℕ) : Measurable (testPair (q:=q) (n:=n) T) := by
  have h1 : Measurable (scaled (q:=q) (n:=n) T) := by
    have hsum : Measurable (fun r : Sample q n => ∑ i, feature T (r i)) :=
      Finset.measurable_sum _ (f := fun i (r : Sample q n) => feature T (r i))
        fun i _ => (measFeature hk).comp (measurable_pi_apply i)
    exact (measurable_const (a := ((↑(n+2):ℝ)⁻¹))).smul hsum
  have h2 : Measurable (fun v : Sample q n => solve (scaled T v)) := solveMeas.comp h1
  have h3 (i : J q) : Measurable (fun v : Sample q n => solve (scaled T v) i) := (measurable_pi_apply _).comp h2
  have h4 : MeasurableSet (univ.pi (fun _ : Fin n => allowed T q)) :=
    MeasurableSet.univ_pi (fun _ => allowedMeas hk)
  have h5 : MeasurableSet {z : Obs q × Obs q × Sample q n | z.1.D ∈ active T ∧ z.2.1.D ∈ active T ∧ z.1.D ≠ z.2.1.D} :=
    ((measActive hk).preimage measurable_fst.fst).inter (((measActive hk).preimage measurable_snd.fst.fst).inter
      (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst.fst).compl)
  have hmark (p : Obs q × Obs q × Sample q n → Obs q) (hp : Measurable p) :
      Measurable (fun z => pairOutcome (slope (scaled T z.2.2)) (p z).2) := by
    have hy : Measurable (fun z => if q = 0 then (p z).2.1 else 0) := by
      by_cases hq : q = 0
      · simp only [if_pos hq]; exact hp.snd.fst
      · simp only [if_neg hq]; exact measurable_const
    have hw (j : Fin q) := (measurable_pi_apply j).comp hp.snd.snd.fst
    refine hy.sub (Finset.measurable_sum Finset.univ (f := fun j z =>
      (p z).2.2.1 j * solve (scaled T z.2.2) (Sum.inr j)) ?_)
    exact fun j _ => (hw j).mul ((h3 _).comp measurable_snd.snd)
  unfold testPair pair
  apply Measurable.ite (h4.preimage measurable_snd.snd) _ measurable_const
  apply Measurable.ite h5 _ measurable_const
  exact ((((measurable_snd.fst.fst.sub measurable_const).mul (hmark _ measurable_fst)).sub
    ((measurable_fst.fst.sub measurable_const).mul (hmark _ measurable_snd.fst))).div
      (measurable_snd.fst.fst.sub measurable_fst.fst)).sub ((h3 _).comp measurable_snd.snd)

private theorem testEq {T : Tuning} {n : ℕ} (x : ℕ → Obs q) (o o' : Obs q) (r : Sample q n)
    (hp : 0 < T.h) (hk : Assumption8 T.K)
    (h0 : x 0 = o) (h1 : x 1 = o') (hr : ∀ i : Fin n, x (i.val+2) = r i) :
    |testPair T (o,o',r)| ≤ |T.tauHatPdd x (n+2)| := by
  unfold testPair
  split
  case isFalse => simp
  case isTrue hout =>
    change r ∈ univ.pi (fun _ => allowed T q) at hout
    have hro (i) : T.wt Side.plus T.h (r i) = 0 := hout i (mem_univ _)
    unfold pair
    split
    case isFalse => simp
    case isTrue h =>
      obtain ⟨ha,hb,hd⟩ := h
      have hplus := plusPair hp hk h0 h1 hr hro ha hb hd
      have hll (j : Fin q) := llPair hp hk h0 h1 hr hro ha hb hd (fun p => p.W j)
      have hminus : T.nuHat Side.minus x (n+2) = solve (scaled T r) := by
        have hzero {o : Obs q} (ho : o.D ∈ active T) : feature T o = 0 := by
          simp [feature,Tuning.wt,Tuning.sideInd,ho.1.not_gt]
        have hs := sumTwo o o' r h0 h1 hr (feature T)
        rw [hzero ha,hzero hb,zero_add,zero_add] at hs
        rw [solve,scaled,← hs]
        simp only [Tuning.nuHat,Tuning.PsiHat1,Tuning.avg,fstR,sndR,
          Prod.fst_sum,Prod.snd_sum,feature]
      have hW : T.betaHatW0 Side.plus x (n+2) ⬝ᵥ slope (scaled T r) =
          ((o'.D-T.dstar)*(o.W ⬝ᵥ slope (scaled T r)) - (o.D-T.dstar)*(o'.W ⬝ᵥ slope (scaled T r)))/(o'.D-o.D) := by
        simp only [Tuning.betaHatW0,Tuning.betaHat0,hll,interpolate,Matrix.cons_val_zero,dotProduct,
          Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hg : T.gammaHat Side.minus x (n+2) = slope (scaled T r) := by
        funext j; rw [Tuning.gammaHat,hminus];rfl
      rw [Tuning.tauHatPdd,hplus,hg,hW,Tuning.alphaHat0,hminus]
      apply le_of_eq; congr 1
      simp only [pairOutcome,interpolate,Matrix.cons_val_zero,Obs.Y,Obs.W]
      split <;> ring

private theorem unpackLaw (hX : IsIIDSample P X O) (n : ℕ) :
    Measure.map (fun ω => (X 0 ω,X 1 ω,fun i : Fin n => X (i.val+2) ω)) P =
      O.law.prod (O.law.prod (sampleLaw O n)) := by
  let := lawD_prob O
  have : IsProbabilityMeasure O.law := by unfold Design.law; infer_instance
  let e (m : ℕ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => Obs q) 0
  have pe (m : ℕ) : MeasurePreserving (e m) (sampleLaw O (m+1)) (O.law.prod (sampleLaw O m)) :=
    measurePreserving_piFinSuccAbove _ _
  have lawProb (k : ℕ) : IsProbabilityMeasure (sampleLaw O k) := by unfold sampleLaw;infer_instance
  have hu := (MeasurePreserving.id O.law).prod (pe n)
  have hf : MeasurePreserving (fun ω (i : Fin (n+2)) => X i.val ω) P (sampleLaw O (n+2)) :=
    ⟨measurable_pi_lambda _ fun i => hX.2.1 _,sampleMap hX _⟩
  have h := (hu.comp ((pe (n+1)).comp hf)).map_eq
  simpa [e,Function.comp_def,Prod.map,Fin.succAbove_zero,Fin.tail] using! h

private theorem fitRestriction {T : Tuning} (hp : 0 < T.h) (hk : Assumption8 T.K)
    (hX : IsIIDSample P X O) (n : ℕ) (hint : Integrable (fun ω => T.tauHatPdd (path X ω) (n+2)) P) :
    ∀ᵐ r ∂sampleLaw O n, r ∈ univ.pi (fun _ => allowed T q) →
    ∀ᵐ o ∂O.law, Integrable (pair T (pairOutcome (slope (scaled T r))) (solve (scaled T r) (.inl 0)) o) O.law := by
  let := lawD_prob O
  have : IsProbabilityMeasure O.law := by unfold Design.law; infer_instance
  have : IsProbabilityMeasure (sampleLaw O n) := by unfold sampleLaw; infer_instance
  let Y := fun ω => (X 0 ω,X 1 ω,fun i : Fin n => X (i.val+2) ω)
  have hY : Measurable Y := (hX.2.1 _).prodMk ((hX.2.1 _).prodMk (measurable_pi_lambda _ fun i => hX.2.1 _))
  have hm : Measurable (testPair (q:=q) (n:=n) T) := measTest hk n
  have hi : Integrable (testPair T) (O.law.prod (O.law.prod (sampleLaw O n))) := by
    rw [← unpackLaw hX n]
    refine (integrable_map_measure hm.aestronglyMeasurable hY.aemeasurable).mpr ?_
    refine hint.mono (hm.comp hY).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact testEq (path X ω) _ _ _ hp hk rfl rfl (fun _ => rfl)
  have hi' := (measurePreserving_prodAssoc O.law O.law (sampleLaw O n)).integrable_comp_of_integrable hi
  filter_upwards [hi'.prod_left_ae] with r hr hro
  have hr' : Integrable (fun p : Obs q × Obs q => testPair T (p.1,p.2,r)) (O.law.prod O.law) := hr
  simpa only [testPair,if_pos hro] using hr'.prod_right_ae

private def supportF (O : Design q) (T : Tuning) :=
  ((O.law.restrict (allowed T q)).map (feature T)).support
private theorem supportAE {T : Tuning} (O : Design q) (hk : Assumption8 T.K) :
    ∀ᵐ o ∂O.law, o ∈ allowed T q → feature T o ∈ supportF O T := by
  rw [← ae_restrict_iff' (allowedMeas hk)]
  exact ae_of_ae_map (measFeature hk).aemeasurable Measure.support_mem_ae

private theorem unitScaled {B : DataPt q} (hi : IsUnit B.1.det) {c : ℝ} (hc : c ≠ 0) :
    IsUnit (c • B).1.det := by
  rw [fstR,det_smul,isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ hc) hi.ne_zero
private theorem slopeScaled {B : DataPt q} (hi : IsUnit B.1.det) {c : ℝ} (hc : c ≠ 0) :
    slope (c • B) = slope B := by
  have hh := unitScaled hi hc
  have hsolve (b : DataPt q) (hb : IsUnit b.1.det) : b.1 *ᵥ solve b = b.2 := by
    rw [solve,mulVec_mulVec,mul_nonsing_inv _ hb,one_mulVec]
  have h : solve (c • B) = solve B := by
    apply Matrix.mulVec_injective_of_det_ne_zero hh.ne_zero
    rw [hsolve _ hh,sndR,fstR,smul_mulVec,hsolve _ hi]
  unfold slope;rw [h]

private theorem supportedFit {T : Tuning} (O : Design q) (hk : Assumption8 T.K) {n : ℕ}
    (h : ∀ᵐ r ∂sampleLaw O n, r ∈ univ.pi (fun _ => allowed T q) → slope (scaled T r) = 0)
    (v : Fin n → DataPt q) (hv : ∀ i, v i ∈ supportF O T) : validFit (∑ i, v i) := by
  let := lawD_prob O
  have : IsProbabilityMeasure O.law := by unfold Design.law;infer_instance
  intro hi
  by_contra hs
  have hc : Continuous (fun y : Fin n → DataPt q => ∑ i, y i) := by fun_prop
  have hd := ((continuous_id.matrix_det.comp continuous_fst).comp hc).continuousAt (x := v)
  have he := (slopeCont hi).comp (hc.continuousAt (x := v))
  have hu : ∀ᶠ y in 𝓝 v, (∑ i, y i).1.det ≠ 0 ∧ slope (∑ i, y i) ≠ 0 :=
    (hd.eventually (isOpen_ne.mem_nhds hi.ne_zero)).and (he.eventually (isOpen_ne.mem_nhds hs))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hu
  let S := fun i => (feature T ⁻¹' ball (v i) δ) ∩ allowed T q
  have hp (i) : 0 < O.law (S i) := by
    have h' := (Measure.mem_support_iff_forall (v i)).mp (hv i) _ (Metric.ball_mem_nhds _ hδ)
    rw [Measure.map_apply (measFeature hk) measurableSet_ball,
      Measure.restrict_apply (measurableSet_ball.preimage (measFeature hk))] at h'
    exact h'
  have hp' : sampleLaw O n (univ.pi S) ≠ 0 := by
    rw [sampleLaw,Measure.pi_pi];exact Finset.prod_ne_zero_iff.mpr fun i _ => (hp i).ne'
  obtain ⟨r,hr,ha⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp' (ae_restrict_of_ae h)
  have hr' := hsub (show (fun i => feature T (r i)) ∈ ball v δ from
    (dist_pi_lt_iff hδ).mpr fun i => (hr i (mem_univ _)).1)
  apply hr'.2
  have heq := ha (fun i _ => (hr i (mem_univ _)).2)
  rw [scaled,slopeScaled (isUnit_iff_ne_zero.mpr hr'.1) (by positivity)] at heq
  exact heq

private theorem padFit {n : ℕ} {S : Set (DataPt q)} (hz : 0 ∈ S)
    (h : ∀ v : Fin (n+4) → DataPt q, (∀ i, v i ∈ S) → validFit (∑ i, v i))
    (v : Fin n → DataPt q) (hv : ∀ i, v i ∈ S)
    (a b : DataPt q) (ha : a ∈ S) (hb : b ∈ S) (l m : ℕ)
    (hl : l = 0 ∨ l = 1 ∨ l = 2) (hm : m = 0 ∨ m = 1 ∨ m = 2) :
    validFit ((∑ i, v i) + l • a + m • b) := by
  have step {k : ℕ} {w : Fin k → DataPt q} (hw : ∀ i, w i ∈ S) (x : DataPt q) (hx : x ∈ S) :
      ∀ i, (Fin.cons x w : Fin (k+1) → DataPt q) i ∈ S := by
    intro i; cases i using Fin.cases <;> simp [hx,hw]
  let aa := if l = 0 then (0:DataPt q) else a
  let ab := if l = 2 then a else 0
  let ba := if m = 0 then (0:DataPt q) else b
  let bb := if m = 2 then b else 0
  have haa : aa ∈ S := by unfold aa;split <;> assumption
  have hab : ab ∈ S := by unfold ab;split <;> assumption
  have hba : ba ∈ S := by unfold ba;split <;> assumption
  have hbb : bb ∈ S := by unfold bb;split <;> assumption
  have hh := h _ (step (step (step (step hv aa haa) ab hab) ba hba) bb hbb)
  have ea : l • a = aa+ab := by rcases hl with rfl|rfl|rfl <;> simp [aa,ab,two_smul]
  have eb : m • b = ba+bb := by rcases hm with rfl|rfl|rfl <;> simp [ba,bb,two_smul]
  rw [ea,eb]
  rw [Fin.sum_univ_succ] at hh
  simp only [Fin.cons_zero,Fin.cons_succ] at hh
  rw [Fin.sum_univ_succ] at hh
  simp only [Fin.cons_zero,Fin.cons_succ] at hh
  rw [Fin.sum_univ_succ] at hh
  simp only [Fin.cons_zero,Fin.cons_succ] at hh
  rw [Fin.sum_univ_succ] at hh
  simp only [Fin.cons_zero,Fin.cons_succ] at hh
  convert hh using 1;abel

private def full (O : Design q) (T : Tuning) (s : Side) (n : ℕ) :=
  ∀ p : Obs q → Prop, (∀ᵐ o ∂O.law, p o) → ∃ x : Sample q n, (∀ i, p (x i)) ∧
    IsUnit (∑ i, T.wt s T.h (x i) • vecMulVec (Sum.elim (T.R1 (x i)) (x i).Z) (Sum.elim (T.R1 (x i)) (x i).W)).det

set_option maxHeartbeats 900000 in
private theorem fullEventually (hX : IsIIDSample P X O) (h8 : Assumption8 K) (hε : 0 < ε)
    (hmi : O.MeansIntegrable ε) (hui : O.DesignUI ε) (hlim : O.MeanLimits)
    (ch cb : ℝ) (hp : 0 < ch) (s : Side) (hinv : IsUnit (O.Psi1 K s).det) :
    ∀ᶠ n in atTop, full O (tuningAt K O.dstar ch cb (n+6)) s n := by
  let T := fun n => tuningAt K O.dstar ch cb (n+6)
  let h := fun n => bwSeq ch (n+6)
  have hN : Tendsto (fun n : ℕ => n+6) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right _ _) tendsto_id
  have hh : Tendsto h atTop (𝓝[>] 0) := (bandwidth hp).comp hN
  have hnh : Tendsto (fun n : ℕ => (n:ℝ)*h n) atTop atTop := by
    have hh0 := (tendsto_nhdsWithin_iff.mp hh).1
    refine (((effective hp).comp hN).atTop_add (hh0.const_mul (-6))).congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply,h,Nat.cast_add,Nat.cast_ofNat]; ring
  have scalar (s : Side) (k : ℕ) : ConvInProb P (fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        wt K s O.dstar (h n) k (X i ω).D) (O.fSide s * kgam K s k 1) := by
    have hconst : (fun t => O.condE (fun _ => 1) (O.dstar+t)) = fun _ => 1 := by
      ext; simp [Design.condE]
    have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
    have ht := weighted hX h8 hh hnh s hε hlim k (fun _ => 1) measurable_const
      (fun _ _ => integrable_const _) (by intro η hη; refine ⟨1,fun d _ => ?_⟩; simpa)
      (by rw [hconst]; exact ⟨1,tendsto_const_nhds⟩)
    have heq : limUnder (sideFilter s) (fun _ => (1:ℝ)) = 1 := tendsto_const_nhds.limUnder_eq
    simpa only [hconst,sideLim,heq,mul_one] using ht
  
  -- The expansion adapts the account proof of Lemma F.3, with signed powers on both sides.
  have hpsi (s : Side) : Tendsto (fun z : ℕ × Ω => (T z.1).PsiHat1 s (path X z.2) z.1)
      (probable P) (𝓝 (O.Psi1 K s)) := by
    refine matLim (G := fun n ω => (T n).PsiHat1 s (path X ω) n) ?_
    intro i j
    have r (T : Tuning) (o : Obs q) (a : Fin 2) : T.R1 o a = ((o.D - T.dstar) / T.h) ^ a.val := by
      fin_cases a <;> simp [Tuning.R1]
    rcases i with i | i <;> rcases j with j | j
    · have ht := scalar s (i.val+j.val)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Sum.elim_inl, r, pow_add,
        Tuning.wt, path, wt, T, tuningAt, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim i.val
        (fun y => y.2.1 j) (by fun_prop) (fun d hd => (hmi d hd).2.1 j)
        (hui.2.1 j) ((hlim s).2.2.1 j)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr, r,
        Tuning.wt, path, wt, T, tuningAt, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim j.val
        (fun y => y.2.2.1 i) (by fun_prop) (fun d hd => (hmi d hd).2.2.1 i)
        (hui.2.2.1 i) ((hlim s).2.2.2.1 i)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₂₁, Sum.elim_inl, Sum.elim_inr, r, Obs.Z, Design.muZ0, Design.muZ, mul_comm, mul_left_comm,
        Tuning.wt, path, wt, Obs.D, T, tuningAt, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim 0
        (fun y => y.2.2.1 i * y.2.1 j) (by fun_prop) (fun d hd => (hmi d hd).2.2.2.1 i j)
        (hui.2.2.2.1 i j) ((hlim s).2.2.2.2.1 i j)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₂₂, Sum.elim_inr, pow_zero, mul_one,
        Tuning.wt, path, wt, T, tuningAt, mul_assoc] using! ht

  have hu := (continuous_id.matrix_det.continuousAt.tendsto.comp (hpsi s)).eventually
    (isOpen_ne.mem_nhds hinv.ne_zero)
  change Tendsto (fun n => P {ω | ¬ ((T n).PsiHat1 s (path X ω) n).det ≠ 0}) atTop (𝓝 0) at hu
  have := hX.1
  filter_upwards [hu.eventually (gt_mem_nhds (show (0:ENNReal) < 1 from one_pos))] with n hn p hpa
  have hp' : ∀ᵐ ω ∂P, ∀ i, p (X i ω) := ae_all_iff.mpr fun i =>
    ae_of_ae_map (hX.2.1 i).aemeasurable (by rw [hX.2.2.1 i];exact hpa)
  have hn' : P {ω | ((T n).PsiHat1 s (path X ω) n).det ≠ 0} ≠ 0 := by
    intro h0
    have h1 := measure_union_le {ω | ((T n).PsiHat1 s (path X ω) n).det ≠ 0}
      {ω | ¬ ((T n).PsiHat1 s (path X ω) n).det ≠ 0} (μ:=P)
    rw [show {ω | ((T n).PsiHat1 s (path X ω) n).det ≠ 0} ∪ {ω | ¬ ((T n).PsiHat1 s (path X ω) n).det ≠ 0} = univ by ext; simp; tauto,measure_univ,h0,zero_add] at h1
    exact hn.not_ge h1
  obtain ⟨ω,hω,ha⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn' (ae_restrict_of_ae hp')
  refine ⟨fun i => X i.val ω,fun i => ha _,?_⟩
  change ((T n).PsiHat1 s (path X ω) n).det ≠ 0 at hω
  rw [Tuning.PsiHat1,Tuning.avg,← Fin.sum_univ_eq_sum_range,det_smul] at hω
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hω)

private theorem activePos {T : Tuning} (hk : Assumption8 T.K) {s : Side} {n : ℕ} (hf : full O T s n) :
    O.lawD {d | T.wt s T.h (d,(0 : Mark q)) ≠ 0} ≠ 0 := by
  intro hz
  let := lawD_prob O
  have h : ∀ᵐ o ∂O.law, T.wt s T.h o = 0 := by
    have he : ∀ᵐ d ∂O.lawD, T.wt s T.h (d,(0 : Mark q)) = 0 := hz
    have hm : Measurable (fun d => T.wt s T.h (d,(0 : Mark q))) := by
      exact (measWt hk s).comp measurable_prodMk_right
    exact Measure.ae_compProd_of_ae_fst O.obs (measurableSet_eq_fun hm measurable_const) he
  obtain ⟨x,hx,hunit⟩ := hf _ h
  simp only [hx,zero_smul,Finset.sum_const_zero] at hunit
  haveI : Nonempty (J q) := ⟨.inl 0⟩
  exact hunit.ne_zero (det_zero)

private theorem transverse {T : Tuning} (hp : 0 < T.h) {n : ℕ} (hf : full O T Side.minus n)
    (hq : q ≠ 0) (B : DataPt q) (hi : IsUnit B.1.det) (b : Fin 2 → ℝ) (hb : b ≠ 0)
    (hk : Assumption8 T.K) : ∃ o : Obs q, feature T o ∈ supportF O T ∧ T.wt Side.minus T.h o ≠ 0 ∧
      T.R1 o ⬝ᵥ b ≠ 0 ∧ ∀ a, line B a ≠ Sum.elim (T.R1 o) o.Z := by
  let := lawD_prob O
  let d := T.dstar-T.h*b 0/b 1
  have hd : ∀ᵐ o ∂O.law, o.D ≠ d := by
    exact Measure.ae_compProd_of_ae_fst O.obs (measurableSet_singleton d).compl
      (by unfold Design.lawD;exact Measure.ae_ne _ _)
  obtain ⟨x,hx,hunit⟩ := hf _ ((supportAE O hk).and hd)
  let A := ∑ i, T.wt Side.minus T.h (x i) • vecMulVec (Sum.elim (T.R1 (x i)) (x i).Z) (Sum.elim (T.R1 (x i)) (x i).W)
  let j : J q := Sum.inr ⟨0,Nat.pos_of_ne_zero hq⟩
  let z := A⁻¹ *ᵥ (B.1 *ᵥ Pi.single j 1)
  have he : B.1⁻¹ *ᵥ (A *ᵥ z) = Pi.single j 1 := by
    unfold z
    have hin : A *ᵥ (A⁻¹ *ᵥ (B.1 *ᵥ Pi.single j 1)) = B.1 *ᵥ Pi.single j 1 := by
      rw [mulVec_mulVec,mul_nonsing_inv A hunit,one_mulVec]
    rw [hin,mulVec_mulVec,nonsing_inv_mul _ hi,one_mulVec]
  by_contra hnone
  have hz : (B.1⁻¹ *ᵥ (A *ᵥ z)) j = 0 := by
    unfold A
    rw [sum_mulVec,mulVec_sum,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h0 : T.wt Side.minus T.h (x i) = 0
    · simp [h0]
    have hs : (x i).D < T.dstar := by
      by_contra h';exact h0 (by simp [Tuning.wt,Tuning.sideInd,h'])
    have hr : T.R1 (x i) ⬝ᵥ b ≠ 0 := by
      intro h
      simp [Tuning.R1,dotProduct,Fin.sum_univ_two] at h
      by_cases h1 : b 1 = 0
      · have h2 : b 0 = 0 := by simpa [h1] using h
        apply hb; funext k;fin_cases k <;> simp [h1,h2]
      apply (hx i).2
      unfold d
      field_simp at h ⊢
      linear_combination h
    have hmem := (hx i).1 (show T.wt Side.plus T.h (x i) = 0 by simp [Tuning.wt,Tuning.sideInd,hs.not_ge])
    obtain ⟨a,ha⟩ := not_forall_not.mp (fun hn => hnone ⟨_,hmem,h0,hr,hn⟩)
    rw [smul_mulVec,vecMulVec_mulVec,← ha,line,mulVec_smul]
    simp [mulVec_smul,mulVec_mulVec,nonsing_inv_mul _ hi,j,embed]
  rw [he,Pi.single_eq_same] at hz
  exact one_ne_zero hz

private theorem localSupport {T : ℕ → Tuning} (hstar : ∀ n, (T n).dstar = O.dstar)
    (hk : ∀ n, (T n).K = K) (h8 : Assumption8 K) (hh : Tendsto (fun n => (T n).h) atTop (𝓝[>] 0))
    (he : 0 < ε) (hl : O.MeanLimits) (hinv : ∀ s, IsUnit (O.Psi1 K s).det) :
    ∀ᶠ n in atTop, ∀ s : Side, ∀ d ≠ O.dstar, (T n).wt s (T n).h (d,(0:Mark q)) ≠ 0 →
      d-O.dstar ∈ sideInt s ε ∧ IsUnit (cv O (d-O.dstar)).det := by
  obtain ⟨R,hR⟩ := h8.2.2.2.2.1
  refine eventually_all.mpr fun s => ?_
  filter_upwards [sideSupport ((nearSide (s:=s) he).and (invCov O K s hl (hinv s))) hh R,
    hh.eventually self_mem_nhdsWithin] with n hn hp d hd hwt
  change 0 < (T n).h at hp
  simp only [Tuning.wt,Tuning.sideInd,Obs.D,hstar,hk] at hwt
  have hu : d-O.dstar ∈ halfLine s := by
    cases s
    · change 0 < d-O.dstar
      apply sub_pos.mpr
      by_contra! h
      exact hwt (by simp [(lt_of_le_of_ne h hd).not_ge])
    · change d-O.dstar < 0
      apply sub_neg.mpr
      by_contra! h
      exact hwt (by simp [h.not_gt])
  have heq : (T n).h * ((d-O.dstar)/(T n).h) = d-O.dstar := mul_div_cancel₀ _ hp.ne'
  have hrad : |(d-O.dstar)/(T n).h| ≤ R := by
    rw [abs_div,abs_of_pos hp]
    by_contra! h; exact hwt (by rw [hR _ (h.trans_le (le_abs_self _)),mul_zero])
  simpa only [heq] using hn _ ((sideScale s hp).mp (by rw [heq];exact hu)) hrad

private theorem inactiveAtom {T : ℕ → Tuning} (hstar : ∀ n, (T n).dstar = O.dstar)
    (hk : ∀ n, (T n).K = K) (h8 : Assumption8 K) (hh : Tendsto (fun n => (T n).h) atTop (𝓝[>] 0)) :
    ∀ᶠ n in atTop, 0 ∈ supportF O (T n) := by
  let := lawD_prob O
  have : IsProbabilityMeasure O.law := by unfold Design.law;infer_instance
  obtain ⟨R,hR⟩ := h8.2.2.2.2.1
  have hd : ∀ᵐ o ∂O.law, o.D ≠ O.dstar := by
    exact Measure.ae_compProd_of_ae_fst O.obs (measurableSet_singleton O.dstar).compl
      (by unfold Design.lawD;exact Measure.ae_ne _ _)
  have hs := ae_all_iff.mpr (fun n => supportAE (T:=T n) O (by rw [hk];exact h8))
  obtain ⟨o,hne,ho⟩ := (hd.and hs).exists
  have ht := (tendsto_nhdsWithin_iff.mp hh).1.mul_const R
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hne))),hh.eventually self_mem_nhdsWithin] with n hn hp
  have hr : R < |o.D-O.dstar| / (T n).h := by
    rw [lt_div_iff₀ hp,mul_comm]; exact hn
  have hz (s : Side) : (T n).wt s (T n).h o = 0 := by
    simp [Tuning.wt,hstar,hk,hR _ (hr.trans_le (le_abs_self _))]
  have h0 : feature (T n) o = 0 := by simp only [feature,hz,zero_mul,zero_smul]; rfl
  rw [← h0]; exact ho n (hz _)

set_option maxHeartbeats 1200000 in
private theorem contradictionAt {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    {M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha} {ch cb : ℝ} {g : Side → ℝ → ℝ} {γ : Side → Vec q}
    {Zε : Set (Vec q)} (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (T : Tuning) (hk : Assumption8 T.K) (hstar : T.dstar = O.dstar) (hp : 0 < T.h)
    (n : ℕ) (hf : ∀ s, full O T s n) (hz : 0 ∈ supportF O T)
    (hl : ∀ s : Side, ∀ d ≠ O.dstar, T.wt s T.h (d,(0:Mark q)) ≠ 0 →
      d-O.dstar ∈ sideInt s ε ∧ IsUnit (cv O (d-O.dstar)).det)
    (hint : Integrable (fun ω => T.tauHatPdd (path X ω) (n+6)) P) : False := by
  let := lawD_prob O
  have : IsProbabilityMeasure O.law := by unfold Design.law;infer_instance
  have hplus (d : ℝ) (h : d ∈ active T) : d-O.dstar ∈ sideInt Side.plus ε ∧ IsUnit (cv O (d-O.dstar)).det :=
    hl Side.plus d (by rw [← hstar]; exact h.1.ne') (wtPos hp hk (o:=(d,(0:Mark q))) h).ne'
  have ho : active T ⊆ Dnbhd O.dstar ε := fun d hd => by simpa using inD (hplus d hd).1 O.dstar
  have hpos : O.lawD (active T) ≠ 0 := by
    intro hzero
    apply activePos hk (hf Side.plus)
    have hne : ∀ᵐ d ∂O.lawD, d ≠ O.dstar := by unfold Design.lawD;exact Measure.ae_ne _ _
    have hmiss : ∀ᵐ d ∂O.lawD, d ∉ active T := by rw [ae_iff];simpa
    have hm : ∀ᵐ d ∂O.lawD, T.wt Side.plus T.h (d,(0:Mark q)) = 0 := by
      filter_upwards [hne,hmiss] with d hd h
      by_cases he : T.dstar ≤ d
      · have ht := lt_of_le_of_ne he (by rw [hstar]; exact hd.symm)
        have hk' : T.K (|d-T.dstar|/T.h) = 0 := by by_contra h';exact h ⟨ht,h'⟩
        simp [Tuning.wt,Obs.D,hk']
      · simp [Tuning.wt,Obs.D,Tuning.sideInd,he]
    exact hm
  have hvar (s : Side) (d : ℝ) (h1 : d-O.dstar ∈ sideInt s ε) (h2 : IsUnit (cv O (d-O.dstar)).det) (b : ℝ) :
      ¬ (∀ᵐ y : Mark q ∂O.obs d, y.1 = b) := by simpa using variation hc s h1 h2 b
  have ha := fitRestriction hp hk hc.sample (n+4) hint
  have hzero : ∀ᵐ r ∂sampleLaw O (n+4), r ∈ univ.pi (fun _ => allowed T q) → q ≠ 0 ∧ slope (scaled T r) = 0 := by
    filter_upwards [ha] with r hr hro
    have ht := hr hro
    let v := slope (scaled T r)
    have hq : q ≠ 0 := by
      intro hq
      apply pairImpossible hk hc.a7.2.2.1 ho hpos _ _ ht
      intro d hd b he
      apply hvar Side.plus d (hplus d hd).1 (hplus d hd).2 b
      have hv : v = 0 := by funext i;exact False.elim (by have := i.isLt;omega)
      change ∀ᵐ y ∂O.obs d, pairOutcome v y = b at he
      simpa [pairOutcome,hq,hv] using he
    refine ⟨hq,?_⟩
    by_contra hv
    apply pairImpossible hk hc.a7.2.2.1 ho hpos _ _ ht
    intro d hd b he
    apply nonconstantW (hplus d hd).2 (ho hd) hc.meansIntegrable _ hv (-b)
    filter_upwards [he] with y hy
    simp only [pairOutcome,if_neg hq,zero_sub] at hy
    exact neg_eq_iff_eq_neg.mp hy
  have hfit := supportedFit O hk (n:=n+4) (hzero.mono fun _ h hr => (h hr).2)
  have hs : ∀ᵐ o ∂O.law, feature T o ∈ supportF O T := by
    filter_upwards [supportAE O hk] with o ho'
    by_cases h : o ∈ allowed T q
    · exact ho' h
    · have h' : T.dstar ≤ o.D := by
        by_contra h';apply h; simp [allowed,Tuning.wt,Tuning.sideInd,h']
      have hw : T.wt Side.minus T.h o = 0 := by simp [Tuning.wt,Tuning.sideInd,h'.not_gt]
      have h0 : feature T o = 0 := by simp only [feature,hw,zero_mul,zero_smul]; rfl
      rw [h0]; exact hz
  have hq : q ≠ 0 := by
    have hx : O.law (allowed T q) ≠ 0 := by
      intro h
      have he := (Measure.mem_support_iff_forall _).mp hz univ (univ_mem)
      rw [Measure.map_apply (measFeature hk) MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,h] at he
      exact lt_irrefl _ he
    have hne : sampleLaw O (n+4) (univ.pi (fun _ => allowed T q)) ≠ 0 := by
      rw [sampleLaw,Measure.pi_pi];exact Finset.prod_ne_zero_iff.mpr fun _ _ => hx
    obtain ⟨r,hr,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne (ae_restrict_of_ae hzero)
    exact (he hr).1
  obtain ⟨x,hx,hI⟩ := hf Side.minus _ hs
  let v := fun i => feature T (x i)
  let B := ∑ i, v i
  have hi : IsUnit B.1.det := by simpa only [B,v,Prod.fst_sum,feature] using hI
  have hpad := padFit hz hfit v hx
  have hv : validFit B := by simpa [B] using hpad 0 0 hz hz 0 0 (Or.inl rfl) (Or.inl rfl)
  obtain ⟨a,ha'⟩ := linearFit hi hv
  have hm := activePos hk (hf Side.minus)
  obtain ⟨d,hd,hh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm (ae_restrict_of_ae
    (Measure.ae_ae_of_ae_compProd (μ:=O.lawD) (κ:=O.obs) hs))
  have hd' : d < T.dstar := by by_contra h;exact hd (by simp [Tuning.wt,Tuning.sideInd,h,Obs.D])
  have hl' := hl Side.minus d (by rw [← hstar];exact hd'.ne) hd
  have hvar' := hvar Side.minus d hl'.1 hl'.2 (T.R1 (d,(0:Mark q)) ⬝ᵥ a)
  obtain ⟨y,hy,hne⟩ := (show ∃ y, feature T (d,y) ∈ supportF O T ∧ y.1 ≠ T.R1 (d,(0:Mark q)) ⬝ᵥ a by
    by_contra! h;exact hvar' (hh.mono fun y hy => h y hy))
  apply perturbPair B hi hv T a ha' (d,y) hd hne
  · intro m hm; simpa [B] using hpad 0 _ hz hy 0 m (Or.inl rfl) (Or.inr hm)
  · intro b hb
    obtain ⟨o,ho',hw,hr,hne'⟩ := transverse hp (hf Side.minus) hq B hi b hb hk
    exact ⟨o,hw,hr,hne',fun l hl => by simpa [B] using hpad _ 0 ho' hz l 0 (Or.inr hl) (Or.inl rfl),
      fun l m hl hm => hpad _ _ ho' hy l m (Or.inr hl) (Or.inr hm)⟩

end RareFits
open RareFits
local instance : Finite Side := Finite.of_surjective (fun b : Bool => if b then Side.plus else Side.minus)
  (by intro s;cases s;exact ⟨true,rfl⟩;exact ⟨false,rfl⟩)

theorem solution {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hui : O.DesignUI ε)
    (hinv : (∀ s : Side, IsUnit (O.Psi1 K s).det) ∧ IsUnit (O.Gamma1 K Side.plus).det)
    (hint : ∀ᶠ n : ℕ in atTop, Integrable (fun ω =>
      Real.sqrt (n * (bwSeq ch n)) * ((tuningAt K O.dstar ch cb n).tauHatPdd (path X ω) n - O.tauPdd g γ)) P) :
    Tendsto (fun n : ℕ => ∫ ω, Real.sqrt (n * (bwSeq ch n)) *
        ((tuningAt K O.dstar ch cb n).tauHatPdd (path X ω) n - O.tauPdd g γ) ∂P) atTop
      (𝓝 (O.eW ⬝ᵥ ((O.Psi1 K Side.plus)⁻¹ *ᵥ O.etaIV K ch Side.plus (g Side.plus) -
          (O.Psi1 K Side.minus)⁻¹ *ᵥ O.etaIV K ch Side.minus (g Side.minus)) +
        ∑ j : Fin q, (γ Side.plus j - γ Side.minus j) *
          ((O.Gamma1 K Side.plus)⁻¹ *ᵥ O.etaW K ch Side.plus j) 0)) := by
  exfalso
  let T := fun n => tuningAt K O.dstar ch cb (n+6)
  have hN : Tendsto (fun n : ℕ => n+6) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right _ _) tendsto_id
  have hh : Tendsto (fun n => (T n).h) atTop (𝓝[>] 0) := (bandwidth hc.ch_pos).comp hN
  have hfull : ∀ᶠ n in atTop, ∀ s : Side, full O (T n) s n := eventually_all.mpr fun s =>
    fullEventually hc.sample hc.a8 hc.eps_pos hc.meansIntegrable hui hc.meanLimits ch cb hc.ch_pos s (hinv.1 s)
  have hloc := localSupport (O:=O) (T:=T) (fun _ => rfl) (fun _ => rfl) hc.a8 hh hc.eps_pos hc.meanLimits hinv.1
  have hzero := inactiveAtom (O:=O) (T:=T) (fun _ => rfl) (fun _ => rfl) hc.a8 hh
  obtain ⟨n,hf,hl,hz,hh',hi⟩ := (hfull.and (hloc.and (hzero.and ((hh.eventually self_mem_nhdsWithin).and (hN.eventually hint))))).exists
  apply contradictionAt hc (T n) hc.a8 rfl hh' n hf hz hl
  have hp : 0 < Real.sqrt (↑(n+6:ℕ)*bwSeq ch (n+6)) := Real.sqrt_pos.mpr (mul_pos (by positivity) hh')
  have := hc.sample.1
  refine ((hi.const_mul (Real.sqrt (↑(n+6:ℕ)*bwSeq ch (n+6)))⁻¹).add (integrable_const (O.tauPdd g γ))).congr ?_
  refine Eventually.of_forall fun ω => ?_
  change (Real.sqrt (↑(n+6:ℕ)*bwSeq ch (n+6)))⁻¹ * (Real.sqrt (↑(n+6:ℕ)*bwSeq ch (n+6)) *
    ((T n).tauHatPdd (path X ω) (n+6) - O.tauPdd g γ)) + O.tauPdd g γ = _
  rw [inv_mul_cancel_left₀ hp.ne',sub_add_cancel]
