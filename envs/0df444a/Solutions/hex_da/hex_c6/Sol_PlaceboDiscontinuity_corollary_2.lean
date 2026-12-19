-- Prove2me | solution 1 for PlaceboDiscontinuity.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:47:02.218107+00:00
-- url     : https://prove2.me/submissions/14b91468-240f-46c8-b1fa-00b7c9557668

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics
import Theorems.hex_7f.hex_9f.Thm_PlaceboDiscontinuity_lemma_F_2
import Theorems.hex_63.hex_f0.Thm_PlaceboDiscontinuity_lemma_F_5
import Theorems.hex_b1.hex_b5.Thm_PlaceboDiscontinuity_lemma_F_7
import Theorems.hex_05.hex_33.Thm_PlaceboDiscontinuity_lemma_F_3
import Theorems.hex_a5.hex_f6.Thm_PlaceboDiscontinuity_lemma_F_4
import Theorems.hex_40.hex_24.Thm_PlaceboDiscontinuity_lemma_F_9
import Theorems.hex_f1.hex_b7.Thm_PlaceboDiscontinuity_lemma_F_10
import Theorems.hex_21.hex_99.Thm_PlaceboDiscontinuity_lemma_F_3_minus
import Theorems.hex_a4.hex_05.Thm_PlaceboDiscontinuity_lemma_F_9_minus

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Set Matrix PlaceboDiscontinuity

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

private theorem noCut (hX : IsIIDSample P X O) :
    ∀ᶠ z in probable P, ∀ i, (X i z.2).D ≠ O.dstar := by
  have ha : ∀ᵐ ω ∂P, ∀ i, (X i ω).D ≠ O.dstar := by
    refine ae_all_iff.mpr fun i => ?_
    have he : ∀ᵐ o ∂P.map (X i), o.1 ≠ O.dstar := by
      rw [hX.2.2.1, Design.law]
      apply Measure.ae_compProd_of_ae_fst _ (measurableSet_singleton _).compl
      unfold Design.lawD
      exact Measure.ae_ne _ _
    exact ae_of_ae_map (hX.2.1 i).aemeasurable he
  change Tendsto (fun _ : ℕ => P {ω | ¬ ∀ i, (X i ω).D ≠ O.dstar}) atTop (𝓝 0)
  rw [ae_iff] at ha
  simp only [ha]; exact tendsto_const_nhds

private theorem matLim {ι : Type*} {A : Matrix ι ι ℝ} {G : ℕ → Ω → Matrix ι ι ℝ}
    (hG : ConvInProbMat P G A) : Tendsto (fun z => G z.1 z.2) (probable P) (𝓝 A) :=
  by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have h := cp.mp (hG i j)
    exact h

private theorem invLim {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {G : ℕ × Ω → Matrix ι ι ℝ} {v : ι → ℝ} {V : ℕ × Ω → ι → ℝ}
    (hG : Tendsto G (probable P) (𝓝 A)) (hA : IsUnit A.det) (hV : Tendsto V (probable P) (𝓝 v)) :
    Tendsto (fun z => (G z)⁻¹ *ᵥ V z) (probable P) (𝓝 (A⁻¹ *ᵥ v)) := by
  have hi := (continuousAt_matrix_inv A (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hA.ne_zero)).tendsto.comp hG
  exact (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp (hi.prodMk_nhds hV)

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

private def γpop (O : Design q) (s : Side) := (O.covZW s)⁻¹ *ᵥ O.covZY s
private def αpop (O : Design q) (s : Side) := sideLim s O.muY - O.muW0 s ⬝ᵥ γpop O s

private theorem population (O : Design q) (K : ℝ → ℝ) (s : Side) (hl : O.MeanLimits)
    (hinv : IsUnit (O.Psi1 K s).det) :
    (O.Psi1 K s)⁻¹ *ᵥ rhs O K s (sideLim s O.muY) (fun j => sideLim s (O.muZY j)) =
      Sum.elim ![αpop O s,0] (γpop O s) ∧
    ∀ j, sideLim s (O.muZY j) - αpop O s * O.muZ0 s j - (O.muZW0 s *ᵥ γpop O s) j = 0 := by
  have hu : IsUnit (O.covZW s).det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    obtain ⟨v,hv,hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have hzero := psiActs O K s hl 0 v
    rw [hv'] at hzero
    have hR : rhs O K s 0 (fun j => O.muZ0 s j * 0 + (0 : Vec q) j) = 0 := by
      ext i; cases i <;> simp [rhs]
    rw [hR] at hzero
    have h' := Matrix.eq_zero_of_mulVec_eq_zero hinv.ne_zero hzero
    apply hv
    funext j
    exact congrFun h' (Sum.inr j)
  have hprod : O.covZW s *ᵥ γpop O s = O.covZY s := by
    rw [γpop,mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,one_mulVec]
  have hzy (j : Fin q) : O.covZY s j = sideLim s (O.muZY j) - O.muZ0 s j * sideLim s O.muY := by
    have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
    exact ((oneSide ((hl s).2.2.2.2.2 j)).sub
      ((oneSide ((hl s).2.2.2.1 j)).mul (oneSide ((hl s).2.1)))).limUnder_eq
  constructor
  · have h := psiActs O K s hl (sideLim s O.muY) (γpop O s)
    simp only [hprod,hzy,add_sub_cancel] at h
    rw [← h,mulVec_mulVec,nonsing_inv_mul _ hinv,one_mulVec]; rfl
  · intro j
    have h := congrFun hprod j
    rw [covProd O s hl,hzy] at h
    unfold αpop; linarith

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


private theorem yofMeas (d : ℝ) :
    Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha => M.Yof d p.2.1 p.1 p.2.2) := by
  have hA : Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha => M.A d p.2.1 p.1 p.2.2.2.2) :=
    (M.measurable_A d).comp (show Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha =>
      (p.2.1, p.1, p.2.2.2.2)) by fun_prop)
  have hS : MeasurableSet {p : 𝒰 × Vec q × Hy × Hw × Ha | M.A d p.2.1 p.1 p.2.2.2.2 = 1} :=
    measurableSet_eq_fun hA measurable_const
  have heq : (fun p : 𝒰 × Vec q × Hy × Hw × Ha => M.Yof d p.2.1 p.1 p.2.2) =
      fun p => if M.A d p.2.1 p.1 p.2.2.2.2 = 1 then M.Y 1 d p.2.1 p.1 p.2.2.1
        else M.Y 0 d p.2.1 p.1 p.2.2.1 := by
    funext p
    unfold Model.Yof Model.Aof
    rcases M.A_binary d p.2.1 p.1 p.2.2.2.2 with h | h <;> simp [h]
  rw [heq]
  exact Measurable.ite hS ((M.measurable_Y 1 d).comp (show Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha =>
      (p.2.1, p.1, p.2.2.1)) by fun_prop))
    ((M.measurable_Y 0 d).comp (show Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha =>
      (p.2.1, p.1, p.2.2.1)) by fun_prop))

private theorem wofMeas (d : ℝ) :
    Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha => M.Wof d p.2.1 p.1 p.2.2) := by
  have hA : Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha => M.A d p.2.1 p.1 p.2.2.2.2) :=
    (M.measurable_A d).comp (show Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha =>
      (p.2.1, p.1, p.2.2.2.2)) by fun_prop)
  have hS : MeasurableSet {p : 𝒰 × Vec q × Hy × Hw × Ha | M.A d p.2.1 p.1 p.2.2.2.2 = 1} :=
    measurableSet_eq_fun hA measurable_const
  have heq : (fun p : 𝒰 × Vec q × Hy × Hw × Ha => M.Wof d p.2.1 p.1 p.2.2) =
      fun p => if M.A d p.2.1 p.1 p.2.2.2.2 = 1 then M.W 1 d p.2.1 p.1 p.2.2.2.1
        else M.W 0 d p.2.1 p.1 p.2.2.2.1 := by
    funext p
    unfold Model.Wof Model.Aof
    rcases M.A_binary d p.2.1 p.1 p.2.2.2.2 with h | h <;> simp [h]
  rw [heq]
  exact Measurable.ite hS ((M.measurable_W 1 d).comp (show Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha =>
      (p.2.1, p.1, p.2.2.2.1)) by fun_prop))
    ((M.measurable_W 0 d).comp (show Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha =>
      (p.2.1, p.1, p.2.2.2.1)) by fun_prop))

private theorem obsMeasNS (d : ℝ) : Measurable (observe M d) := by
  have hA : Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha => M.Aof d p.2.1 p.1 p.2.2) :=
    (M.measurable_A d).comp (show Measurable (fun p : 𝒰 × Vec q × Hy × Hw × Ha =>
      (p.2.1, p.1, p.2.2.2.2)) by fun_prop)
  exact (yofMeas d).prodMk ((wofMeas d).prodMk (measurable_snd.fst.prodMk hA))

private theorem pushWNS (hg : Generates M O) (d : ℝ) :
    M.lawW_D d = (O.obs d).map (fun y => y.2.1) := by
  have he : O.obs d = (M.lawD d).map (observe M d) := hg.2 d
  rw [he,Measure.map_map (by fun_prop) (obsMeasNS d)]; rfl

/-- Without sharpness: given `D = d, Z = z, U = u` (`z ∈ Z(ε)`), the conditional means of `Y` and
of `h(W)` equal those given `D = d, U = u` (exclusion and Assumption 2b). -/
private theorem condNS (hz : M.IsPlaceboSupport ε Zε) (h2 : M.Assumption2 ε Zε) {d : ℝ}
    (hd : d ∈ Dnbhd M.dstar ε)
    (h : Vec q → ℝ) (hm : Measurable h) {C : ℝ} (hb : ∀ w, |h w| ≤ C) (u : 𝒰) :
    ∀ᵐ z ∂M.zGivenDU (d,u),
      (∫ η, M.Yof d z u η ∂M.noise (d,z,u)) = M.EY_DU d u ∧
      (∫ η, h (M.Wof d z u η) ∂M.noise (d,z,u)) = ∫ w, h w ∂M.lawW_DU d u := by
  have hz' : ∀ᵐ z ∂M.zGivenDU (d,u), z ∈ Zε := hz.2 _ hd u
  obtain ⟨Ar,hAr,hAe⟩ := h2.2.2.2.2.2
  let G : Hy × Ha → ℝ := fun y => if Ar d y.2 = 1 then M.Yr 1 d u y.1 else M.Yr 0 d u y.1
  have hG : Measurable G := by
    refine Measurable.ite (measurableSet_eq_fun ((hAr d).comp measurable_snd) measurable_const) ?_ ?_
    · exact (M.measurable_Yr 1 d).comp (show Measurable (fun y : Hy × Ha => (u,y.1)) by fun_prop)
    · exact (M.measurable_Yr 0 d).comp (show Measurable (fun y : Hy × Ha => (u,y.1)) by fun_prop)
  have hYG (z) (hZ : z ∈ Zε) : M.Yof d z u =ᵐ[M.noise (d,z,u)] (fun η => G (η.1, η.2.2)) := by
    filter_upwards [h2.2.2.2.1 d hd z hZ u 1 (by simp), h2.2.2.2.1 d hd z hZ u 0 (by simp),
      hAe d hd z hZ u] with η h1 h0 hA
    unfold Model.Yof Model.Aof
    simp only [G]
    rw [← hA]
    rcases M.A_binary d z u η.2.2 with ha | ha
    · rw [ha]; simp [h0]
    · rw [ha]; simp [h1]
  have hYm : Measurable (fun p : Vec q × Hy × Hw × Ha => M.Yof d p.1 u p.2) :=
    (yofMeas d).comp (show Measurable (fun p : Vec q × Hy × Hw × Ha => (u,p)) by fun_prop)
  have hy : M.EY_DU d u = ∫ p, G (p.2.1, p.2.2.2) ∂M.lawDU d u := by
    apply integral_congr_ae
    rw [duLaw]
    apply Measure.ae_compProd_of_ae_ae
    · exact measurableSet_eq_fun hYm (hG.comp (show Measurable (fun p : Vec q × Hy × Hw × Ha =>
        (p.2.1, p.2.2.2)) by fun_prop))
    · filter_upwards [hz'] with z hZ using hYG z hZ
  obtain ⟨ν,hν⟩ := h2.2.1
  obtain ⟨W,hW,hWe⟩ := h2.2.2.2.2.1
  have hmeas : Measurable (fun e => h (W u e)) := hm.comp (hW.comp measurable_prodMk_left)
  have hWW (z) (hZ : z ∈ Zε) : (fun η => M.Wof d z u η) =ᵐ[M.noise (d,z,u)] (fun η => W u η.2.1) := by
    filter_upwards [hWe d hd z hZ u 1 (by simp), hWe d hd z hZ u 0 (by simp)] with η h1 h0
    unfold Model.Wof Model.Aof
    rcases M.A_binary d z u η.2.2 with ha | ha
    · rw [ha]; exact h0
    · rw [ha]; exact h1
  have hw (z) (hZ : z ∈ Zε) : (∫ η, h (M.Wof d z u η) ∂M.noise (d,z,u)) = ∫ e, h (W u e) ∂ν u := by
    rw [← hν d hd z hZ u,integral_map (by fun_prop) hmeas.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hWW z hZ] with η hη
    exact congrArg h hη
  have hw' : (∫ w, h w ∂M.lawW_DU d u) = ∫ e, h (W u e) ∂ν u := by
    have hmw : Measurable (fun p : Vec q × Hy × Hw × Ha => M.Wof d p.1 u p.2) :=
      (wofMeas d).comp (show Measurable (fun p : Vec q × Hy × Hw × Ha => (u,p)) by fun_prop)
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
  rw [integral_congr_ae (hYG z hZ),hy]
  have hj := h2.1 d hd z hZ u
  have heq := congrArg (fun μ => ∫ y : Hy × Ha, G y ∂μ) hj
  simp only [integral_map (by fun_prop : Measurable (fun η : Hy × Hw × Ha => (η.1,η.2.2))).aemeasurable
    hG.aestronglyMeasurable, integral_map (by fun_prop : Measurable (fun p : Vec q × Hy × Hw × Ha =>
      (p.2.1,p.2.2.2))).aemeasurable hG.aestronglyMeasurable] at heq
  exact heq

/-- IV orthogonality on the observed data, without sharpness: for `d = d* + t` on side `s`,
`E[(Y − a − Wᵀv) r(Z) | D = d] = 0` when the bridge `h` equals `a + wᵀv` almost surely. -/
private theorem orthNS (hg : Generates M O) (hz : M.IsPlaceboSupport ε Zε)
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
  rw [pushWNS hg] at he
  have he' := ae_of_ae_map (show AEMeasurable (fun y : Mark q => y.2.1) (O.obs d) by fun_prop) he
  have heq : (fun y : Mark q => (y.1 - (a + y.2.1 ⬝ᵥ v)) * r y.2.2.1) =ᵐ[O.obs d] F := by
    filter_upwards [he'] with y hy; simp only [F,hy]
  have hi' : Integrable F (O.obs d) := hi.congr heq
  unfold Design.condE
  have hgen : O.obs d = (M.lawD d).map (observe M d) := hg.2 d
  rw [integral_congr_ae heq,hgen,integral_map (obsMeasNS d).aemeasurable hf.aestronglyMeasurable]
  rw [hgen] at hi'
  have hif : Integrable (fun p => F (observe M d p)) (M.lawD d) := hi'.comp_measurable (obsMeasNS d)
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
  have hu' := condNS hz h2 (inD ht M.dstar) h hm hb u
  refine Eq.trans ?_ (show (∫ _ : Vec q, (0:ℝ) ∂M.zGivenDU (d,u)) = 0 by simp)
  apply integral_congr_ae
  filter_upwards [hu',hiaz] with z hz' hzint
  change (∫ η, (M.Yof d z u η - h (M.Wof d z u η)) * r z ∂M.noise (d,z,u)) = 0
  by_cases hrz : r z = 0
  · simp [hrz]
  have hmW : Measurable (M.Wof d z u) :=
    (wofMeas d).comp (show Measurable (fun η : Hy × Hw × Ha => (u,z,η)) by fun_prop)
  have hwi : Integrable (fun η => h (M.Wof d z u η)) (M.noise (d,z,u)) :=
    (integrable_const C).mono' (hm.comp hmW).aestronglyMeasurable
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _)
  have hyi : Integrable (M.Yof d z u) (M.noise (d,z,u)) := by
    change Integrable (fun η => (M.Yof d z u η - h (M.Wof d z u η)) * r z) (M.noise (d,z,u)) at hzint
    refine ((hzint.mul_const (r z)⁻¹).add hwi).congr (Eventually.of_forall fun η => ?_)
    simp [mul_inv_cancel_right₀ hrz]
  rw [integral_mul_const,integral_sub hyi hwi,hz'.1,hz'.2,hbridge,sub_self,zero_mul]

end Structural

section Ident
variable {𝒰 Hy Hw Ha : Type*} [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw]
    [MeasurableSpace Ha] {M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha} {Zε : Set (Vec q)}
    {ch cb : ℝ} {g : Side → ℝ → ℝ} {γ : Side → Vec q}

private theorem sideBridge (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (s : Side) :
    ∃ h : ℝ → Vec q → ℝ, Measurable (fun p : ℝ × Vec q => h p.1 p.2) ∧ ∃ C : ℝ,
      (∀ t ∈ sideInt s ε, ∀ w, |h t w| ≤ C) ∧
      (∀ t ∈ sideInt s ε, ∀ᵐ u ∂M.lawU (M.dstar+t),
        M.EY_DU (M.dstar+t) u = ∫ w, h t w ∂M.lawW_DU (M.dstar+t) u) ∧
      (∀ t ∈ sideInt s ε, ∀ᵐ w ∂M.lawW_D (M.dstar+t), h t w = g s t + w ⬝ᵥ γ s) := by
  obtain ⟨hp, hm, hbp, hbm, heq1⟩ := hc.a5
  cases s with
  | plus =>
    obtain ⟨C,hC⟩ := hbp.2.1
    refine ⟨hp, hbp.1, C, hC, ?_, ?_⟩
    · intro t ht
      have hd : M.dstar+t ∈ Dplus M.dstar ε := ⟨lt_add_of_pos_right _ ht.1,add_lt_add_right ht.2 _⟩
      simpa using hbp.2.2 _ hd
    · intro t ht
      have hd : M.dstar+t ∈ Dplus M.dstar ε := ⟨lt_add_of_pos_right _ ht.1,add_lt_add_right ht.2 _⟩
      simpa using heq1.1 _ hd
  | minus =>
    obtain ⟨C,hC⟩ := hbm.2.1
    refine ⟨hm, hbm.1, C, hC, ?_, ?_⟩
    · intro t ht
      have hd : M.dstar+t ∈ Dminus M.dstar ε :=
        ⟨by rw [sub_eq_add_neg]; exact add_lt_add_right ht.1 _,add_lt_of_neg_right _ ht.2⟩
      simpa using hbm.2.2 _ hd
    · intro t ht
      have hd : M.dstar+t ∈ Dminus M.dstar ε :=
        ⟨by rw [sub_eq_add_neg]; exact add_lt_add_right ht.1 _,add_lt_of_neg_right _ ht.2⟩
      simpa using heq1.2 _ hd


/-- The conditional-mean identities on each side: `μ_y = g + μ_wᵀγ` and
`μ_{z_jy} = g μ_{z_j} + Σ_k μ_{z_jw_k} γ_k`. -/
private theorem condIdent (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (s : Side) (t : ℝ) (ht : t ∈ sideInt s ε) :
    O.muY t = g s t + ∑ k, O.muW k t * γ s k ∧
    ∀ j, O.muZY j t = g s t * O.muZ j t + ∑ k, O.muZW j k t * γ s k := by
  obtain ⟨h, hm, C, hb, hbri, heq⟩ := sideBridge hc s
  have hgen := hc.gen
  have hd := hc.meansIntegrable _ (inD ht O.dstar)
  have hm' : Measurable (h t) := hm.comp measurable_prodMk_left
  have hw (k) := (hd.2.1 k).mul_const (γ s k)
  have hw' := integrable_finsetSum Finset.univ fun k _ => hw k
  constructor
  · have hor := orthNS hgen hc.support hc.a2 s t ht _ hm' (hb t ht) (hbri t ht) _ _ (heq t ht)
      (fun _ => 1) measurable_const (by
        rw [← hgen.1]; simp only [mul_one, dotProduct]
        exact hd.1.sub ((integrable_const _).add hw'))
    rw [← hgen.1] at hor
    simp only [Design.condE, mul_one, dotProduct] at hor
    have hw'' : Integrable (fun y : Mark q => g s t + ∑ k, y.2.1 k * γ s k) (O.obs (O.dstar+t)) :=
      (integrable_const _).add hw'
    rw [integral_sub hd.1 hw'', integral_add (integrable_const _) hw',
      integral_finsetSum _ (fun k _ => hw k)] at hor
    simp only [integral_mul_const, integral_const, probReal_univ, one_smul] at hor
    simp only [Design.muY, Design.muW, Design.condE]; linarith
  · intro j
    have hzk (k) := (hd.2.2.2.1 j k).mul_const (γ s k)
    have hzk' := integrable_finsetSum Finset.univ fun k _ => hzk k
    have hz := hd.2.2.1 j
    have hzy := hd.2.2.2.2 j
    have hform : (fun y : Mark q => (y.1 - (g s t + y.2.1 ⬝ᵥ γ s)) * y.2.2.1 j) =
        fun y => y.2.2.1 j * y.1 - g s t * y.2.2.1 j - ∑ k, y.2.2.1 j * y.2.1 k * γ s k := by
      funext y
      simp only [dotProduct]
      rw [show (y.1 - (g s t + ∑ i, y.2.1 i * γ s i)) * y.2.2.1 j =
          y.2.2.1 j * y.1 - g s t * y.2.2.1 j - (∑ i, y.2.1 i * γ s i) * y.2.2.1 j by ring,
        Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    have hint : Integrable (fun y : Mark q => (y.1 - (g s t + y.2.1 ⬝ᵥ γ s)) * y.2.2.1 j)
        (O.obs (O.dstar+t)) := by
      rw [hform]; exact (hzy.sub (hz.const_mul _)).sub hzk'
    have hor := orthNS hgen hc.support hc.a2 s t ht _ hm' (hb t ht) (hbri t ht) _ _ (heq t ht)
      (fun z => z j) (measurable_pi_apply j) (by rw [← hgen.1]; exact hint)
    rw [← hgen.1] at hor
    simp only [Design.condE] at hor
    have hA : Integrable (fun y : Mark q => y.2.2.1 j * y.1 - g s t * y.2.2.1 j) (O.obs (O.dstar+t)) :=
      hzy.sub (hz.const_mul _)
    rw [hform, integral_sub hA hzk',
      integral_sub (f := fun y : Mark q => y.2.2.1 j * y.1) (g := fun y => g s t * y.2.2.1 j) hzy
        (hz.const_mul _),
      integral_finsetSum _ fun k _ => hzk k] at hor
    simp only [integral_mul_const, integral_const_mul] at hor
    simp only [Design.muZY, Design.muZ, Design.muZW, Design.condE]; linarith

/-- The population moment vector of the local IV regression equals `Ψ_{±,1}(g_±(0), 0, γ_±)`. -/
private theorem rhsIdent (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (s : Side) :
    rhs O K s (sideLim s O.muY) (fun j => sideLim s (O.muZY j)) =
      O.Psi1 K s *ᵥ Sum.elim ![gDer s (g s) 0, 0] (γ s) := by
  have hl := hc.meanLimits
  have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
  have hg0 : Tendsto (g s) (sideFilter s) (𝓝 (gDer s (g s) 0)) := by
    have h := oneSide ((hc.biasLimits.1 s).1 0 (by norm_num))
    simpa only [iteratedDeriv_zero, gDer] using h
  have hev := nearSide (s := s) hc.eps_pos
  have hY : sideLim s O.muY = gDer s (g s) 0 + O.muW0 s ⬝ᵥ γ s := by
    have hlim : Tendsto (fun t => g s t + ∑ k, O.muW k t * γ s k) (sideFilter s)
        (𝓝 (gDer s (g s) 0 + O.muW0 s ⬝ᵥ γ s)) :=
      hg0.add (tendsto_finsetSum _ fun k _ => (oneSide ((hl s).2.2.1 k)).mul_const (γ s k))
    refine (hlim.congr' ?_).limUnder_eq
    filter_upwards [hev] with t ht using ((condIdent hc s t ht).1).symm
  have hZY (j : Fin q) : sideLim s (O.muZY j) = O.muZ0 s j * sideLim s O.muY + (O.covZW s *ᵥ γ s) j := by
    have hlim : Tendsto (fun t => g s t * O.muZ j t + ∑ k, O.muZW j k t * γ s k) (sideFilter s)
        (𝓝 (gDer s (g s) 0 * O.muZ0 s j + (O.muZW0 s *ᵥ γ s) j)) :=
      (hg0.mul (oneSide ((hl s).2.2.2.1 j))).add
        (tendsto_finsetSum _ fun k _ => (oneSide ((hl s).2.2.2.2.1 j k)).mul_const (γ s k))
    have hL : sideLim s (O.muZY j) = gDer s (g s) 0 * O.muZ0 s j + (O.muZW0 s *ᵥ γ s) j :=
      (hlim.congr' (by filter_upwards [hev] with t ht using ((condIdent hc s t ht).2 j).symm)).limUnder_eq
    rw [hL, covProd O s hl, hY]
    ring
  have h := psiActs O K s hl (sideLim s O.muY) (γ s)
  rw [show sideLim s O.muY - O.muW0 s ⬝ᵥ γ s = gDer s (g s) 0 by rw [hY]; ring] at h
  rw [h]
  congr 1
  funext j; rw [hZY j]

end Ident

private theorem bandwidth (hc : 0 < c) :
    Tendsto (bwSeq c) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_zero, Function.comp_def] using!
      ((tendsto_rpow_neg_atTop (show 0 < (1 / 5 : ℝ) by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul c
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change 0 < c * (n : ℝ) ^ (-(1/5 : ℝ))
    positivity

private theorem nhTop {ch : ℝ} (hch : 0 < ch) :
    Tendsto (fun n : ℕ => (n : ℝ) * bwSeq ch n) atTop atTop := by
  have h : ∀ᶠ n : ℕ in atTop, ch * (n : ℝ) ^ (4/5 : ℝ) = (n : ℝ) * bwSeq ch n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    unfold bwSeq
    rw [show (4/5 : ℝ) = 1 + (-(1/5)) by norm_num, Real.rpow_add hn', Real.rpow_one]; ring
  refine Tendsto.congr' h (Tendsto.const_mul_atTop hch ?_)
  exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop


section Lims
variable {𝒰 Hy Hw Ha : Type*} [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw]
    [MeasurableSpace Ha] {M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha} {Zε : Set (Vec q)}
    {ch cb : ℝ} {g : Side → ℝ → ℝ} {γ : Side → Vec q}

set_option maxHeartbeats 3000000 in
/-- Probability limits (along `probable P`) of the local design objects at a bandwidth `hn`. -/
private theorem genLims (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hui : O.DesignUI ε) (hn : ℕ → ℝ) (hh : Tendsto hn atTop (𝓝[>] 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * hn n) atTop atTop)
    (s : Side) (hΨ : IsUnit (O.Psi1 K s).det) (hΓ : IsUnit (O.Gamma1 K s).det) :
    Tendsto (fun z : ℕ × Ω => (⟨K, O.dstar, hn z.1, hn z.1⟩ : Tuning).PsiHat1 s (path X z.2) z.1)
      (probable P) (𝓝 (O.Psi1 K s)) ∧
    Tendsto (fun z : ℕ × Ω => (⟨K, O.dstar, hn z.1, hn z.1⟩ : Tuning).nuHat s (path X z.2) z.1)
      (probable P) (𝓝 (Sum.elim ![gDer s (g s) 0, 0] (γ s))) ∧
    Tendsto (fun z : ℕ × Ω => (⟨K, O.dstar, hn z.1, hn z.1⟩ : Tuning).PsiHat2 s (path X z.2) z.1)
      (probable P) (𝓝 (O.Psi2 K s)) ∧
    Tendsto (fun z : ℕ × Ω => (⟨K, O.dstar, hn z.1, hn z.1⟩ : Tuning).OmegaHat s (path X z.2) z.1)
      (probable P) (𝓝 (O.Omega K s)) ∧
    ∀ j, Tendsto (fun z : ℕ × Ω =>
      (⟨K, O.dstar, hn z.1, hn z.1⟩ : Tuning).betaHat0 s (path X z.2) z.1 (fun o => o.W j))
      (probable P) (𝓝 (O.muW0 s j)) := by
  have hX := hc.sample
  have h8 := hc.a8
  have hε := hc.eps_pos
  have hlim := hc.meanLimits
  have hmi := hc.meansIntegrable
  let T := fun n : ℕ => (⟨K, O.dstar, hn n, hn n⟩ : Tuning)
  have scalar (s : Side) (k : ℕ) : ConvInProb P (fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      wt K s O.dstar (hn n) k (X i ω).D) (O.fSide s * kgam K s k 1) := by
    have hconst : (fun t => O.condE (fun _ => 1) (O.dstar+t)) = fun _ => 1 := by
      ext; simp [Design.condE]
    have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
    have ht := weighted hX h8 hh hnh s hε hlim k (fun _ => 1) measurable_const
      (fun _ _ => integrable_const _) (by intro η hη; refine ⟨1,fun d _ => ?_⟩; simpa)
      (by rw [hconst]; exact ⟨1,tendsto_const_nhds⟩)
    have heq : limUnder (sideFilter s) (fun _ => (1:ℝ)) = 1 := tendsto_const_nhds.limUnder_eq
    simpa only [hconst,sideLim,heq,mul_one] using ht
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
        Tuning.wt, path, wt, T, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim i.val
        (fun y => y.2.1 j) (by fun_prop) (fun d hd => (hmi d hd).2.1 j)
        (hui.2.1 j) ((hlim s).2.2.1 j)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr, r,
        Tuning.wt, path, wt, T, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim j.val
        (fun y => y.2.2.1 i) (by fun_prop) (fun d hd => (hmi d hd).2.2.1 i)
        (hui.2.2.1 i) ((hlim s).2.2.2.1 i)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₂₁, Sum.elim_inl, Sum.elim_inr, r, Obs.Z, Design.muZ0, Design.muZ, mul_comm, mul_left_comm,
        Tuning.wt, path, wt, Obs.D, T, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim 0
        (fun y => y.2.2.1 i * y.2.1 j) (by fun_prop) (fun d hd => (hmi d hd).2.2.2.1 i j)
        (hui.2.2.2.1 i j) ((hlim s).2.2.2.2.1 i j)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₂₂, Sum.elim_inr, pow_zero, mul_one,
        Tuning.wt, path, wt, T, mul_assoc] using! ht
  have hpsi2 (s : Side) : Tendsto (fun z : ℕ × Ω => (T z.1).PsiHat2 s (path X z.2) z.1)
      (probable P) (𝓝 (O.Psi2 K s)) := by
    refine matLim (G := fun n ω => (T n).PsiHat2 s (path X ω) n) ?_
    intro i j
    have r (T : Tuning) (o : Obs q) (a : Fin 3) : T.R2 o a = ((o.D - T.dstar) / T.b) ^ a.val := by
      fin_cases a <;> simp [Tuning.R2]
    rcases i with i | i <;> rcases j with j | j
    · have ht := scalar s (i.val+j.val)
      simpa only [Tuning.PsiHat2, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi2, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Sum.elim_inl, r, pow_add,
        Tuning.wt, path, wt, T, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim i.val
        (fun y => y.2.1 j) (by fun_prop) (fun d hd => (hmi d hd).2.1 j)
        (hui.2.1 j) ((hlim s).2.2.1 j)
      simpa only [Tuning.PsiHat2, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi2, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr, r,
        Tuning.wt, path, wt, T, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim j.val
        (fun y => y.2.2.1 i) (by fun_prop) (fun d hd => (hmi d hd).2.2.1 i)
        (hui.2.2.1 i) ((hlim s).2.2.2.1 i)
      simpa only [Tuning.PsiHat2, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi2, Matrix.fromBlocks_apply₂₁, Sum.elim_inl, Sum.elim_inr, r, Obs.Z, Design.muZ0, Design.muZ, mul_comm, mul_left_comm,
        Tuning.wt, path, wt, Obs.D, T, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim 0
        (fun y => y.2.2.1 i * y.2.1 j) (by fun_prop) (fun d hd => (hmi d hd).2.2.2.1 i j)
        (hui.2.2.2.1 i j) ((hlim s).2.2.2.2.1 i j)
      simpa only [Tuning.PsiHat2, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi2, Matrix.fromBlocks_apply₂₂, Sum.elim_inr, pow_zero, mul_one,
        Tuning.wt, path, wt, T, mul_assoc] using! ht
  have hnu : Tendsto (fun z : ℕ × Ω => (T z.1).nuHat s (path X z.2) z.1)
      (probable P) (𝓝 (Sum.elim ![gDer s (g s) 0, 0] (γ s))) := by
    have he : (O.Psi1 K s)⁻¹ *ᵥ rhs O K s (sideLim s O.muY) (fun j => sideLim s (O.muZY j)) =
        Sum.elim ![gDer s (g s) 0, 0] (γ s) := by
      rw [rhsIdent hc s, mulVec_mulVec, nonsing_inv_mul _ hΨ, one_mulVec]
    rw [← he]
    unfold Tuning.nuHat
    refine invLim (hpsi s) hΨ ?_
    have r (t : Tuning) (o : Obs q) (a : Fin 2) : t.R1 o a = ((o.D - t.dstar) / t.h) ^ a.val := by
      fin_cases a <;> simp [Tuning.R1]
    refine tendsto_pi_nhds.mpr fun i => ?_
    cases i with
    | inl a =>
      have ht := cp.mp (weighted hX h8 hh hnh s hε hlim a.val (fun y => y.1) measurable_fst
        (fun d hd => (hmi d hd).1) hui.1 ((hlim s).2.1))
      simpa only [Tuning.avg,Tuning.wt,T,r,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
        wt,Obs.D,rhs,Sum.elim_inl,Obs.Y,path,mul_assoc,mul_comm,mul_left_comm] using! ht
    | inr j =>
      have ht := cp.mp (weighted hX h8 hh hnh s hε hlim 0 (fun y => y.2.2.1 j * y.1) (by fun_prop)
        (fun d hd => (hmi d hd).2.2.2.2 j) (hui.2.2.2.2 j) ((hlim s).2.2.2.2.2 j))
      change Tendsto _ _ (𝓝 (O.fSide s * kgam K s 0 1 * sideLim s (O.muZY j))) at ht
      simpa only [Tuning.avg,Tuning.wt,T,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
        wt,Obs.D,one_mul,rhs,Sum.elim_inr,Obs.Y,Obs.Z,path,pow_zero,mul_one,mul_assoc,mul_comm,mul_left_comm] using! ht
  have hG : Tendsto (fun z : ℕ × Ω => (T z.1).GammaHat1 s (path X z.2) z.1)
      (probable P) (𝓝 (O.Gamma1 K s)) := by
    refine matLim (G := fun n ω => (T n).GammaHat1 s (path X ω) n) ?_
    intro i b
    have ht := scalar s (i.val+b.val)
    have r (t : Tuning) (o : Obs q) (a : Fin 2) : t.R1 o a = ((o.D - t.dstar) / t.h)^a.val := by
      fin_cases a <;> simp [Tuning.R1]
    simpa only [Tuning.GammaHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, vecMulVec_apply, r, Design.Gamma1, Matrix.of_apply, Tuning.wt,
      T, path, wt, mul_assoc, pow_add] using! ht
  have hw (j : Fin q) : Tendsto (fun z : ℕ × Ω => (T z.1).betaHat0 s (path X z.2) z.1 (fun o => o.W j))
      (probable P) (𝓝 (O.muW0 s j)) := by
    let b : Fin 2 → ℝ := ![O.muW0 s j,0]
    have hb : Tendsto (fun z : ℕ × Ω => (T z.1).llCoef s (path X z.2) z.1 (fun o => o.W j))
        (probable P) (𝓝 b) := by
      have he : (O.Gamma1 K s)⁻¹ *ᵥ (O.Gamma1 K s *ᵥ b) = b := by
        rw [mulVec_mulVec,nonsing_inv_mul _ hΓ,one_mulVec]
      conv_rhs => rw [← he]
      unfold Tuning.llCoef
      refine invLim hG hΓ ?_
      refine tendsto_pi_nhds.mpr fun i => ?_
      have r (t : Tuning) (o : Obs q) (a : Fin 2) : t.R1 o a = ((o.D - t.dstar) / t.h)^a.val := by
        fin_cases a <;> simp [Tuning.R1]
      have ht := cp.mp (weighted hX h8 hh hnh s hε hlim i.val (fun y => y.2.1 j) (by fun_prop)
        (fun d hd => (hmi d hd).2.1 j) (hui.2.1 j) ((hlim s).2.2.1 j))
      have heq : (O.Gamma1 K s *ᵥ b) i = O.fSide s * kgam K s i.val 1 * O.muW0 s j := by
        simp [b,Design.Gamma1,mulVec,dotProduct,Fin.sum_univ_two]
      rw [heq]
      simpa only [Tuning.avg,Tuning.wt,T,r,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
        wt,Obs.D,Obs.W,path,mul_assoc,mul_comm,mul_left_comm] using! ht
    exact tendsto_pi_nhds.mp hb 0
  have hom : Tendsto (fun z : ℕ × Ω => (T z.1).OmegaHat s (path X z.2) z.1) (probable P)
      (𝓝 (O.Omega K s)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have r (t : Tuning) (o : Obs q) (a : Fin 2) : t.R1 o a = ((o.D - t.dstar) / t.h) ^ a.val := by
      fin_cases a <;> simp [Tuning.R1]
    cases i with
    | inl a =>
      have ht := cp.mp (scalar s (a.val + 2))
      have hv : (O.Omega K s) (Sum.inl a) = O.fSide s * kgam K s (a.val+2) 1 := by
        fin_cases a <;> simp [Design.Omega]
      rw [hv]
      refine ht.congr fun z => ?_
      simp only [Tuning.OmegaHat, Tuning.avg, Tuning.wt, T, r, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, wt, Obs.D, path, Sum.elim_inl]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
    | inr j =>
      have ht := cp.mp (weighted hX h8 hh hnh s hε hlim 2 (fun y => y.2.2.1 j) (by fun_prop)
        (fun d hd => (hmi d hd).2.2.1 j) (hui.2.2.1 j) ((hlim s).2.2.2.1 j))
      simpa only [Tuning.OmegaHat, Tuning.avg, Tuning.wt, T, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, wt, Obs.D, Obs.Z, path, Design.Omega, Sum.elim_inr, Design.muZ0,
        Design.muZ, mul_assoc, mul_comm, mul_left_comm] using! ht
  exact ⟨hpsi s, hnu, hpsi2 s, hom, hw⟩

set_option maxHeartbeats 3000000 in
/-- Probability limits of the local design matrices `Ψ̂_{±,1}`, `Ψ̂_{±,2}` and of `Ω̂_±` at a bandwidth `hn`
(no invertibility needed). -/
private theorem designLims (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hui : O.DesignUI ε) (hn : ℕ → ℝ) (hh : Tendsto hn atTop (𝓝[>] 0))
    (hnh : Tendsto (fun n : ℕ => (n : ℝ) * hn n) atTop atTop)
    (s : Side) :
    Tendsto (fun z : ℕ × Ω => (⟨K, O.dstar, hn z.1, hn z.1⟩ : Tuning).PsiHat1 s (path X z.2) z.1)
      (probable P) (𝓝 (O.Psi1 K s)) ∧
    Tendsto (fun z : ℕ × Ω => (⟨K, O.dstar, hn z.1, hn z.1⟩ : Tuning).PsiHat2 s (path X z.2) z.1)
      (probable P) (𝓝 (O.Psi2 K s)) ∧
    Tendsto (fun z : ℕ × Ω => (⟨K, O.dstar, hn z.1, hn z.1⟩ : Tuning).OmegaHat s (path X z.2) z.1)
      (probable P) (𝓝 (O.Omega K s)) := by
  have hX := hc.sample
  have h8 := hc.a8
  have hε := hc.eps_pos
  have hlim := hc.meanLimits
  have hmi := hc.meansIntegrable
  let T := fun n : ℕ => (⟨K, O.dstar, hn n, hn n⟩ : Tuning)
  have scalar (s : Side) (k : ℕ) : ConvInProb P (fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      wt K s O.dstar (hn n) k (X i ω).D) (O.fSide s * kgam K s k 1) := by
    have hconst : (fun t => O.condE (fun _ => 1) (O.dstar+t)) = fun _ => 1 := by
      ext; simp [Design.condE]
    have : (sideFilter s).NeBot := by cases s <;> unfold sideFilter <;> infer_instance
    have ht := weighted hX h8 hh hnh s hε hlim k (fun _ => 1) measurable_const
      (fun _ _ => integrable_const _) (by intro η hη; refine ⟨1,fun d _ => ?_⟩; simpa)
      (by rw [hconst]; exact ⟨1,tendsto_const_nhds⟩)
    have heq : limUnder (sideFilter s) (fun _ => (1:ℝ)) = 1 := tendsto_const_nhds.limUnder_eq
    simpa only [hconst,sideLim,heq,mul_one] using ht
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
        Tuning.wt, path, wt, T, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim i.val
        (fun y => y.2.1 j) (by fun_prop) (fun d hd => (hmi d hd).2.1 j)
        (hui.2.1 j) ((hlim s).2.2.1 j)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr, r,
        Tuning.wt, path, wt, T, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim j.val
        (fun y => y.2.2.1 i) (by fun_prop) (fun d hd => (hmi d hd).2.2.1 i)
        (hui.2.2.1 i) ((hlim s).2.2.2.1 i)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₂₁, Sum.elim_inl, Sum.elim_inr, r, Obs.Z, Design.muZ0, Design.muZ, mul_comm, mul_left_comm,
        Tuning.wt, path, wt, Obs.D, T, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim 0
        (fun y => y.2.2.1 i * y.2.1 j) (by fun_prop) (fun d hd => (hmi d hd).2.2.2.1 i j)
        (hui.2.2.2.1 i j) ((hlim s).2.2.2.2.1 i j)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₂₂, Sum.elim_inr, pow_zero, mul_one,
        Tuning.wt, path, wt, T, mul_assoc] using! ht
  have hpsi2 (s : Side) : Tendsto (fun z : ℕ × Ω => (T z.1).PsiHat2 s (path X z.2) z.1)
      (probable P) (𝓝 (O.Psi2 K s)) := by
    refine matLim (G := fun n ω => (T n).PsiHat2 s (path X ω) n) ?_
    intro i j
    have r (T : Tuning) (o : Obs q) (a : Fin 3) : T.R2 o a = ((o.D - T.dstar) / T.b) ^ a.val := by
      fin_cases a <;> simp [Tuning.R2]
    rcases i with i | i <;> rcases j with j | j
    · have ht := scalar s (i.val+j.val)
      simpa only [Tuning.PsiHat2, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi2, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Sum.elim_inl, r, pow_add,
        Tuning.wt, path, wt, T, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim i.val
        (fun y => y.2.1 j) (by fun_prop) (fun d hd => (hmi d hd).2.1 j)
        (hui.2.1 j) ((hlim s).2.2.1 j)
      simpa only [Tuning.PsiHat2, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi2, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr, r,
        Tuning.wt, path, wt, T, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim j.val
        (fun y => y.2.2.1 i) (by fun_prop) (fun d hd => (hmi d hd).2.2.1 i)
        (hui.2.2.1 i) ((hlim s).2.2.2.1 i)
      simpa only [Tuning.PsiHat2, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi2, Matrix.fromBlocks_apply₂₁, Sum.elim_inl, Sum.elim_inr, r, Obs.Z, Design.muZ0, Design.muZ, mul_comm, mul_left_comm,
        Tuning.wt, path, wt, Obs.D, T, mul_assoc] using! ht
    · have ht := weighted hX h8 hh hnh s hε hlim 0
        (fun y => y.2.2.1 i * y.2.1 j) (by fun_prop) (fun d hd => (hmi d hd).2.2.2.1 i j)
        (hui.2.2.2.1 i j) ((hlim s).2.2.2.2.1 i j)
      simpa only [Tuning.PsiHat2, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi2, Matrix.fromBlocks_apply₂₂, Sum.elim_inr, pow_zero, mul_one,
        Tuning.wt, path, wt, T, mul_assoc] using! ht
  have hom : Tendsto (fun z : ℕ × Ω => (T z.1).OmegaHat s (path X z.2) z.1) (probable P)
      (𝓝 (O.Omega K s)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have r (t : Tuning) (o : Obs q) (a : Fin 2) : t.R1 o a = ((o.D - t.dstar) / t.h) ^ a.val := by
      fin_cases a <;> simp [Tuning.R1]
    cases i with
    | inl a =>
      have ht := cp.mp (scalar s (a.val + 2))
      have hv : (O.Omega K s) (Sum.inl a) = O.fSide s * kgam K s (a.val+2) 1 := by
        fin_cases a <;> simp [Design.Omega]
      rw [hv]
      refine ht.congr fun z => ?_
      simp only [Tuning.OmegaHat, Tuning.avg, Tuning.wt, T, r, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, wt, Obs.D, path, Sum.elim_inl]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
    | inr j =>
      have ht := cp.mp (weighted hX h8 hh hnh s hε hlim 2 (fun y => y.2.2.1 j) (by fun_prop)
        (fun d hd => (hmi d hd).2.2.1 j) (hui.2.2.1 j) ((hlim s).2.2.2.1 j))
      simpa only [Tuning.OmegaHat, Tuning.avg, Tuning.wt, T, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, wt, Obs.D, Obs.Z, path, Design.Omega, Sum.elim_inr, Design.muZ0,
        Design.muZ, mul_assoc, mul_comm, mul_left_comm] using! ht
  exact ⟨hpsi s, hpsi2 s, hom⟩

end Lims

private theorem eqPsi1 (K : ℝ → ℝ) (d ch cb : ℝ) (n : ℕ) (s : Side) (x : ℕ → Obs q) :
    (tuningAt K d ch cb n).PsiHat1 s x n = (⟨K, d, bwSeq ch n, bwSeq ch n⟩ : Tuning).PsiHat1 s x n := by
  simp only [tuningAt, Tuning.PsiHat1, Tuning.wt, Tuning.R1, Tuning.sideInd] <;> rfl
private theorem eqNu (K : ℝ → ℝ) (d ch cb : ℝ) (n : ℕ) (s : Side) (x : ℕ → Obs q) :
    (tuningAt K d ch cb n).nuHat s x n = (⟨K, d, bwSeq ch n, bwSeq ch n⟩ : Tuning).nuHat s x n := by
  simp only [tuningAt, Tuning.nuHat, Tuning.PsiHat1, Tuning.wt, Tuning.R1, Tuning.sideInd] <;> rfl
private theorem eqPsi2 (K : ℝ → ℝ) (d ch cb : ℝ) (n : ℕ) (s : Side) (x : ℕ → Obs q) :
    (tuningAt K d ch cb n).PsiHat2 s x n = (⟨K, d, bwSeq cb n, bwSeq cb n⟩ : Tuning).PsiHat2 s x n := by
  simp only [tuningAt, Tuning.PsiHat2, Tuning.wt, Tuning.R2, Tuning.sideInd] <;> rfl
private theorem eqOm (K : ℝ → ℝ) (d ch cb : ℝ) (n : ℕ) (s : Side) (x : ℕ → Obs q) :
    (tuningAt K d ch cb n).OmegaHat s x n = (⟨K, d, bwSeq ch n, bwSeq ch n⟩ : Tuning).OmegaHat s x n := by
  simp only [tuningAt, Tuning.OmegaHat, Tuning.wt, Tuning.R1, Tuning.sideInd] <;> rfl
private theorem eqBw (K : ℝ → ℝ) (d ch cb : ℝ) (n : ℕ) (x : ℕ → Obs q) (j : Fin q) :
    (tuningAt K d ch cb n).betaHatW0 Side.plus x n j =
      (⟨K, d, bwSeq ch n, bwSeq ch n⟩ : Tuning).betaHat0 Side.plus x n (fun o => o.W j) := by
  simp only [tuningAt, Tuning.betaHatW0, Tuning.betaHat0, Tuning.llCoef, Tuning.GammaHat1, Tuning.wt,
    Tuning.R1, Tuning.sideInd] <;> rfl

private theorem tVecMul {α ι κ : Type*} [Fintype ι] {l : Filter α} {u : α → ι → ℝ}
    {A : α → Matrix ι κ ℝ} {u0 : ι → ℝ} {A0 : Matrix ι κ ℝ}
    (hu : Tendsto u l (𝓝 u0)) (hA : Tendsto A l (𝓝 A0)) :
    Tendsto (fun z => u z ᵥ* A z) l (𝓝 (u0 ᵥ* A0)) :=
  (continuous_fst.matrix_vecMul continuous_snd).continuousAt.tendsto.comp (hu.prodMk_nhds hA)

private theorem tMulVec {α ι κ : Type*} [Fintype κ] {l : Filter α} {u : α → κ → ℝ}
    {A : α → Matrix ι κ ℝ} {u0 : κ → ℝ} {A0 : Matrix ι κ ℝ}
    (hA : Tendsto A l (𝓝 A0)) (hu : Tendsto u l (𝓝 u0)) :
    Tendsto (fun z => A z *ᵥ u z) l (𝓝 (A0 *ᵥ u0)) :=
  (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp (hA.prodMk_nhds hu)

private theorem tDot {α ι : Type*} [Fintype ι] {l : Filter α} {u v : α → ι → ℝ} {u0 v0 : ι → ℝ}
    (hu : Tendsto u l (𝓝 u0)) (hv : Tendsto v l (𝓝 v0)) :
    Tendsto (fun z => u z ⬝ᵥ v z) l (𝓝 (u0 ⬝ᵥ v0)) :=
  (continuous_fst.dotProduct continuous_snd).continuousAt.tendsto.comp (hu.prodMk_nhds hv)

private theorem tInv {α ι : Type*} [Fintype ι] [DecidableEq ι] {l : Filter α}
    {G : α → Matrix ι ι ℝ} {A : Matrix ι ι ℝ} (hG : Tendsto G l (𝓝 A)) (hA : IsUnit A.det) :
    Tendsto (fun z => (G z)⁻¹) l (𝓝 A⁻¹) :=
  (continuousAt_matrix_inv A (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hA.ne_zero)).tendsto.comp hG

private theorem tEntry {α ι κ : Type*} {l : Filter α} {G : α → Matrix ι κ ℝ} {A : Matrix ι κ ℝ}
    (hG : Tendsto G l (𝓝 A)) (i : ι) (j : κ) : Tendsto (fun z => G z i j) l (𝓝 (A i j)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG i) j



/-! ## Side-generic local bias lemmas -/

private theorem taylorLeft {f : ℝ → ℝ} (he : 0 < ε) (hf : ContDiffOn ℝ 3 f (Ioo (-ε) 0))
    (hl : ∀ m ≤ 2, HasSideLim Side.minus (iteratedDeriv m f)) :
    Tendsto (fun t => (f t - gDer Side.minus f 0 - t * gDer Side.minus f 1) / t^2)
      (𝓝[<] 0) (𝓝 (gDer Side.minus f 2 / 2)) := by
  have hd (m : ℕ) (hm : m ≤ 2) : Tendsto (iteratedDeriv m f) (𝓝[<] 0) (𝓝 (gDer Side.minus f m)) := by
    obtain ⟨L,hL⟩ := hl m hm
    change Tendsto _ (𝓝[<] 0) _ at hL
    simpa only [gDer, sideLim, sideFilter, hL.limUnder_eq] using hL
  have h0 := hd 0 (by decide)
  have h1 := hd 1 (by decide)
  have h2 := hd 2 le_rfl
  rw [iteratedDeriv_zero] at h0
  rw [iteratedDeriv_one] at h1
  rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hI : Tendsto (fun t : ℝ => t) (𝓝[<] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds (f := id) tendsto_id
  have hc (x : ℝ) (hx : x ∈ Ioo (-ε) 0) := hf.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hab : -ε < 0 := neg_lt_zero.mpr he
  refine HasDerivAt.lhopital_zero_left_on_Ioo (f' := fun t => deriv f t - gDer Side.minus f 1)
    (g' := fun t => 2*t) hab ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simpa using! (((hc x hx).differentiableAt (by norm_num)).hasDerivAt.sub_const
      (gDer Side.minus f 0)).sub ((hasDerivAt_id' x).mul_const (gDer Side.minus f 1))
  · intro x hx; simpa using! (hasDerivAt_id' x).pow 2
  · exact fun x hx => mul_ne_zero (by norm_num) hx.2.ne
  · simpa using (h0.sub_const (gDer Side.minus f 0)).sub (hI.mul_const (gDer Side.minus f 1))
  · simpa using hI.pow 2
  · refine HasDerivAt.lhopital_zero_left_on_Ioo (f' := deriv (deriv f)) (g' := fun _ => 2) hab
      ?_ ?_ (fun _ _ => by norm_num) ?_ ?_ (h2.div_const 2)
    · intro x hx
      have hcd : ContDiffAt ℝ 1 (deriv f) x := (hc x hx).derivWithin (by norm_num)
      exact hcd.differentiableAt_one.hasDerivAt.sub_const _
    · intro x hx; simpa using (hasDerivAt_id' x).const_mul 2
    · simpa using h1.sub_const (gDer Side.minus f 1)
    · simpa using hI.const_mul 2

private theorem taylorRight {f : ℝ → ℝ} (he : 0 < ε) (hf : ContDiffOn ℝ 3 f (Ioo 0 ε))
    (hl : ∀ m ≤ 2, HasSideLim Side.plus (iteratedDeriv m f)) :
    Tendsto (fun t => (f t - gDer Side.plus f 0 - t * gDer Side.plus f 1) / t^2)
      (𝓝[>] 0) (𝓝 (gDer Side.plus f 2 / 2)) := by
  have hd (m : ℕ) (hm : m ≤ 2) : Tendsto (iteratedDeriv m f) (𝓝[>] 0) (𝓝 (gDer Side.plus f m)) := by
    obtain ⟨L,hL⟩ := hl m hm
    change Tendsto _ (𝓝[>] 0) _ at hL
    simpa only [gDer, sideLim, sideFilter, hL.limUnder_eq] using hL
  have h0 := hd 0 (by decide)
  have h1 := hd 1 (by decide)
  have h2 := hd 2 le_rfl
  rw [iteratedDeriv_zero] at h0
  rw [iteratedDeriv_one] at h1
  rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hI : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds (f := id) tendsto_id
  have hc (x : ℝ) (hx : x ∈ Ioo 0 ε) := hf.contDiffAt (isOpen_Ioo.mem_nhds hx)
  refine HasDerivAt.lhopital_zero_right_on_Ioo (f' := fun t => deriv f t - gDer Side.plus f 1)
    (g' := fun t => 2*t) he ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simpa using! (((hc x hx).differentiableAt (by norm_num)).hasDerivAt.sub_const
      (gDer Side.plus f 0)).sub ((hasDerivAt_id' x).mul_const (gDer Side.plus f 1))
  · intro x hx; simpa using! (hasDerivAt_id' x).pow 2
  · exact fun x hx => mul_ne_zero (by norm_num) hx.1.ne'
  · simpa using (h0.sub_const (gDer Side.plus f 0)).sub (hI.mul_const (gDer Side.plus f 1))
  · simpa using hI.pow 2
  · refine HasDerivAt.lhopital_zero_right_on_Ioo (f' := deriv (deriv f)) (g' := fun _ => 2) he
      ?_ ?_ (fun _ _ => by norm_num) ?_ ?_ (h2.div_const 2)
    · intro x hx
      have hcd : ContDiffAt ℝ 1 (deriv f) x := (hc x hx).derivWithin (by norm_num)
      exact hcd.differentiableAt_one.hasDerivAt.sub_const _
    · intro x hx; simpa using (hasDerivAt_id' x).const_mul 2
    · simpa using h1.sub_const (gDer Side.plus f 1)
    · simpa using hI.const_mul 2

/-- The second-order Taylor quotient on either side. -/
private theorem taylorSide (s : Side) {f : ℝ → ℝ} (he : 0 < ε) (hf : ContDiffOn ℝ 3 f (sideInt s ε))
    (hl : ∀ m ≤ 2, HasSideLim s (iteratedDeriv m f)) :
    Tendsto (fun t => (f t - gDer s f 0 - t * gDer s f 1) / t^2)
      (sideFilter s) (𝓝 (gDer s f 2 / 2)) := by
  cases s
  · exact taylorRight he hf hl
  · exact taylorLeft he hf hl

private theorem wtSupp (hk : Assumption8 K) {R : ℝ} (hR : ∀ u, R < |u| → K u = 0) (s : Side)
    {d₀ h x : ℝ} (hh : 0 < h) (hx : x ≠ d₀) (k : ℕ)
    (hw : wt K s d₀ h k x ≠ 0) : (x - d₀)/h ∈ halfLine s ∧ |(x-d₀)/h| ≤ R := by
  have hK : K (|x - d₀| / h) ≠ 0 := by
    intro h0; apply hw; simp [wt, Tuning.wt, Obs.D, h0]
  have hle : |(x-d₀)/h| ≤ R := by
    by_contra hc
    push_neg at hc
    apply hK; apply hR
    rw [abs_div, abs_of_pos hh] at hc
    rwa [abs_of_nonneg (by positivity)]
  refine ⟨?_, hle⟩
  cases s with
  | plus =>
    by_contra hneg
    apply hw
    have : ¬ d₀ ≤ x := by
      intro hle'
      exact hneg (show 0 < (x-d₀)/h from
        div_pos (lt_of_le_of_ne (sub_nonneg.mpr hle') (sub_ne_zero.mpr hx).symm) hh)
    simp [wt, Tuning.wt, Tuning.sideInd, Obs.D, this]
  | minus =>
    by_contra hneg
    apply hw
    have : ¬ x < d₀ := by
      intro hlt
      exact hneg (show (x-d₀)/h < 0 from div_neg_of_neg_of_pos (sub_neg.mpr hlt) hh)
    simp [wt, Tuning.wt, Tuning.sideInd, Obs.D, this]

private theorem remainderBoundS (hk : Assumption8 K) {h : ℕ → ℝ} (hc : Tendsto h atTop (𝓝[>] 0))
    (s : Side) {f : ℝ → ℝ} {a : ℝ} (ha : Tendsto f (sideFilter s) (𝓝 a)) (k : ℕ) (d₀ : ℝ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      0 ≤ e n ∧ ∀ x ≠ d₀, wt K s d₀ (h n) k x = 0 ∨ |f (x-d₀)-a| ≤ e n := by
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  let S := fun n => insert (0:ℝ) ((fun u => |f (h n * u) - a|) '' {u | u ∈ halfLine s ∧ |u| ≤ R})
  have hS (n) : (0:ℝ) ∈ S n := mem_insert _ _
  have hu (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, δ ∈ upperBounds (S n) := by
    have hp : ∀ᶠ t in sideFilter s, |f t - a| < δ := by
      filter_upwards [Metric.tendsto_nhds.mp ha δ hδ] with t ht; rwa [Real.dist_eq] at ht
    filter_upwards [sideSupport hp hc R] with n hn
    intro y hy
    rcases hy with rfl | ⟨u,hu,rfl⟩
    · exact hδ.le
    · exact (hn u hu.1 hu.2).le
  refine ⟨fun n => sSup (S n), ?_, ?_⟩
  · refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [hu _ (half_pos hδ)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_csSup ⟨_,hn⟩ (hS n))]
    exact (csSup_le ⟨_,hS n⟩ hn).trans_lt (half_lt_self hδ)
  · filter_upwards [hu 1 one_pos, hc.eventually self_mem_nhdsWithin] with n hn hp
    change 0 < h n at hp
    refine ⟨le_csSup ⟨_,hn⟩ (hS n), fun x hx => ?_⟩
    by_cases hw : wt K s d₀ (h n) k x = 0
    · exact Or.inl hw
    right
    obtain ⟨h1,h2⟩ := wtSupp hk hR s hp hx k hw
    refine le_csSup ⟨_,hn⟩ (Or.inr ⟨(x-d₀)/h n, ⟨h1,h2⟩, ?_⟩)
    simp only [mul_div_cancel₀ _ hp.ne']

/-- A local average with a mark `m` and a deterministic factor `f(D − d*)` tending to `a` on the
side: `n⁻¹ Σ w_k(D_i) m_i f(D_i − d*) → f_± γ_k μ_m a`. -/
private theorem markBiasS (hX : IsIIDSample P X O) (hk : Assumption8 K) {h : ℕ → ℝ}
    (hc : Tendsto h atTop (𝓝[>] 0)) (hnh : Tendsto (fun n : ℕ => (n:ℝ)*h n) atTop atTop) (s : Side)
    (he : 0 < ε) (hl : O.MeanLimits) (k : ℕ)
    (m : Mark q → ℝ) (hm : Measurable m) (hi : ∀ d ∈ Dnbhd O.dstar ε, Integrable m (O.obs d))
    (hui : O.UIOn m (Dnbhd O.dstar ε)) (hlim : HasSideLim s (fun t => O.condE m (O.dstar+t)))
    {f : ℝ → ℝ} {a : ℝ} (ha : Tendsto f (sideFilter s) (𝓝 a)) :
    Tendsto (fun z : ℕ × Ω => (z.1:ℝ)⁻¹ * ∑ i ∈ Finset.range z.1,
      wt K s O.dstar (h z.1) k (X i z.2).D * m (X i z.2).2 * f ((X i z.2).D - O.dstar))
      (probable P) (𝓝 (O.fSide s * kgam K s k 1 * sideLim s (fun t => O.condE m (O.dstar+t)) * a)) := by
  have hz := weighted hX hk hc hnh s he hl k m hm hi hui hlim
  obtain ⟨e,he0,he'⟩ := remainderBoundS hk hc s ha k O.dstar
  let t := fun n y => e n * |m y|
  obtain ⟨Mb,hM⟩ := hui 1 one_pos
  have hb (d) (hd : d ∈ Dnbhd O.dstar ε) : O.condE (fun y => |m y|) d ≤ |Mb|+1 := by
    let S := {y | Mb < |m y|}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hm.abs
    have hi' := (hi d hd).abs.indicator hS
    refine (integral_mono (hi d hd).abs ((integrable_const |Mb|).add hi') ?_).trans ?_
    · intro y
      change |m y| ≤ |Mb| + S.indicator (fun z => |m z|) y
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]; exact le_add_of_nonneg_left (abs_nonneg _)
      · rw [indicator_of_notMem hy, add_zero]; exact (le_of_not_gt hy).trans (le_abs_self _)
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) hi', integral_indicator hS]
      simpa [S] using add_le_add_right (hM d hd).le |Mb|
  have htb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dnbhd O.dstar ε, O.condE (fun y => |t n y|) d ≤ N := by
    refine ⟨|Mb|+1, ?_⟩
    filter_upwards [he',he0.eventually (gt_mem_nhds one_pos)] with n hn hlt d hd
    simp only [Design.condE,t,abs_mul,abs_abs,abs_of_nonneg hn.1, integral_const_mul]
    simpa using! mul_le_mul (show e n ≤ 1 from le_of_lt hlt) (hb d hd)
      (integral_nonneg fun _ => abs_nonneg _) zero_le_one
  have htl (u : ℝ) (hu : u ∈ halfLine s) :
      Tendsto (fun n => O.condE (t n) (O.dstar + h n*u)) atTop (𝓝 0) := by
    have hs := sideSupport (nearSide (s := s) he) hc |u|
    have hlim := he0.mul_const (|Mb|+1)
    rw [zero_mul] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [he'] with n hn
      exact integral_nonneg fun y => mul_nonneg hn.1 (abs_nonneg _)
    · filter_upwards [he',hs] with n hn hs'
      rw [Design.condE]; unfold t; rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hb _ (inD (hs' u hu le_rfl) O.dstar)) hn.1
  obtain ⟨hit,htt,_⟩ := mean_weighted hk hc he hl s k t (fun n => measurable_const.mul hm.abs)
    (fun n d hd => (hi d hd).abs.const_mul _) htb 0 htl
  rw [mul_zero] at htt
  let w := fun n => wt K s O.dstar (h n) k
  let F := fun n (o : Obs q) => sg s k * (w n o.D * t n o.2)
  have hp := hc.eventually self_mem_nhdsWithin
  have hwp n (hp : 0 < h n) d : |w n d| = sg s k * w n d := wtAbs hk s k O.dstar d hp
  have hF0 : ∀ᶠ n in atTop, ∀ o, 0 ≤ F n o := by
    filter_upwards [he',hp] with n hn hn' o
    have h1 : 0 ≤ sg s k * w n o.D := by rw [← hwp n hn']; exact abs_nonneg _
    have h2 : 0 ≤ t n o.2 := mul_nonneg hn.1 (abs_nonneg _)
    change 0 ≤ sg s k * (w n o.D * t n o.2)
    rw [← mul_assoc]; exact mul_nonneg h1 h2
  have hFE : ∀ᶠ n in atTop, (fun o => |F n o - 0|) = F n := by
    filter_upwards [hF0] with n hn
    funext o
    rw [sub_zero, abs_of_nonneg (hn o)]
  have hd := perturb hX F (fun _ _ => 0) 0 (by intro δ hδ; simp [hδ.not_ge])
    (by filter_upwards [hit,hFE] with n hn h; rw [h]; exact hn.const_mul _)
    (by
      have := htt.const_mul (sg s k)
      rw [mul_zero] at this
      refine this.congr' ?_
      filter_upwards [hFE] with n hn
      rw [hn, ← integral_const_mul])
  have hZ := (cp.mp hz).mul_const a
  have hD := cp.mp hd
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [Metric.tendsto_nhds.mp hZ _ (half_pos hδ), Metric.tendsto_nhds.mp hD _ (half_pos hδ),
    highN.eventually he', highN.eventually hp, noCut hX] with z h1 h2 hn hn' hne
  refine lt_of_le_of_lt (dist_triangle _ _ _) (lt_of_lt_of_eq (add_lt_add (lt_of_le_of_lt ?_ h2) h1) (add_halves δ))
  simp only [Real.dist_eq,sub_zero]
  rw [mul_assoc, Finset.sum_mul, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (z.1:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_))
    (by positivity)).trans (le_abs_self _)
  intro i _
  change |w z.1 (X i z.2).D * m (X i z.2).2 * f _ - w z.1 (X i z.2).D * m (X i z.2).2 * a| ≤
    sg s k * (w z.1 (X i z.2).D * (e z.1 * |m (X i z.2).2|))
  rw [← mul_sub, abs_mul, abs_mul, hwp _ hn', show sg s k * (w z.1 (X i z.2).D * (e z.1 * |m (X i z.2).2|)) =
    sg s k * w z.1 (X i z.2).D * |m (X i z.2).2| * e z.1 by ring]
  have hnn : 0 ≤ sg s k * w z.1 (X i z.2).D * |m (X i z.2).2| := by
    rw [← hwp _ hn']; positivity
  rcases hn.2 _ (hne i) with h | h
  · simp [w,h]
  · exact mul_le_mul_of_nonneg_left h hnn


section Cor2Alg

private theorem eDot (β : Vec q) (v : Fin 2 ⊕ Fin q → ℝ) :
    Sum.elim ![1, 0] β ⬝ᵥ v = v (Sum.inl 0) + ∑ j, β j * v (Sum.inr j) := by
  simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- Exact decomposition of `N(τ̂^rbc − τ_pdd)`. -/
private theorem rbcDecomp (T : Tuning) (x : ℕ → Obs q) (n : ℕ) (O : Design q) (g : Side → ℝ → ℝ)
    (γ : Side → Vec q) (N hh : ℝ) :
    N * (T.tauHatRbc x n - O.tauPdd g γ) =
      T.eHatW x n ⬝ᵥ (N • (T.nuHat Side.plus x n -
          Sum.elim ![gDer Side.plus (g Side.plus) 0, hh * gDer Side.plus (g Side.plus) 1] (γ Side.plus)) -
          (T.PsiHat1 Side.plus x n)⁻¹ *ᵥ (N • T.etaHatIV Side.plus x n)) -
      T.eHatW x n ⬝ᵥ (N • (T.nuHat Side.minus x n -
          Sum.elim ![gDer Side.minus (g Side.minus) 0, hh * gDer Side.minus (g Side.minus) 1] (γ Side.minus)) -
          (T.PsiHat1 Side.minus x n)⁻¹ *ᵥ (N • T.etaHatIV Side.minus x n)) +
      ∑ j, ((γ Side.plus j - γ Side.minus j) * (N * (T.betaHatW0 Side.plus x n j - O.muW0 Side.plus j)) -
        (T.gammaHat Side.plus x n j - T.gammaHat Side.minus x n j) *
          ((T.GammaHat1 Side.plus x n)⁻¹ *ᵥ (N • T.etaHatW Side.plus x n j)) 0) := by
  have hE : ∀ v, T.eHatW x n ⬝ᵥ v = v (Sum.inl 0) + ∑ j, T.betaHatW0 Side.plus x n j * v (Sum.inr j) :=
    fun v => eDot _ v
  have hsum : ∑ j, ((γ Side.plus j - γ Side.minus j) * (N * (T.betaHatW0 Side.plus x n j - O.muW0 Side.plus j)) -
        (T.gammaHat Side.plus x n j - T.gammaHat Side.minus x n j) *
          ((T.GammaHat1 Side.plus x n)⁻¹ *ᵥ (N • T.etaHatW Side.plus x n j)) 0) =
      N * (∑ j, T.betaHatW0 Side.plus x n j * γ Side.plus j) - N * (∑ j, T.betaHatW0 Side.plus x n j * γ Side.minus j)
      - N * (∑ j, O.muW0 Side.plus j * γ Side.plus j) + N * (∑ j, O.muW0 Side.plus j * γ Side.minus j)
      - N * ∑ j, (T.gammaHat Side.plus x n j - T.gammaHat Side.minus x n j) *
          ((T.GammaHat1 Side.plus x n)⁻¹ *ᵥ T.etaHatW Side.plus x n j) 0 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum]
  have h1 : T.gammaHat Side.plus x n = fun j => T.nuHat Side.plus x n (Sum.inr j) := rfl
  have h2 : T.gammaHat Side.minus x n = fun j => T.nuHat Side.minus x n (Sum.inr j) := rfl
  simp only [Tuning.tauHatRbc, Tuning.tauHatPdd, Tuning.alphaHat0, Design.tauPdd, Matrix.mulVec_smul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, hE]
  simp only [Pi.sub_apply, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, h1, h2,
    smul_eq_mul]
  simp only [dotProduct, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  simp only [mul_left_comm N]
  ring

/-- The `+`-score applied to a vector, block by block. -/
private theorem sPdot (T : Tuning) (x : ℕ → Obs q) (n : ℕ) (γ : Side → Vec q) (V : XIdxP q → ℝ)
    (Sp : Fin 2 ⊕ Fin q → ℝ) (Bp : Fin 3 ⊕ Fin q → ℝ) (Sw : Fin q → Fin 2 → ℝ) (Bw : Fin q → Fin 3 → ℝ)
    (θ : ℝ) (h1 : ∀ c, V (Sum.inl c) = Sp c) (h2 : ∀ c, V (Sum.inr (Sum.inl c)) = θ * Bp c)
    (h3 : ∀ j k, V (Sum.inr (Sum.inr (Sum.inl (j, k)))) = Sw j k)
    (h4 : ∀ j k, V (Sum.inr (Sum.inr (Sum.inr (j, k)))) = θ * Bw j k) :
    T.sHatP γ x n ⬝ᵥ V =
      T.eHatW x n ⬝ᵥ ((T.PsiHat1 Side.plus x n)⁻¹ *ᵥ Sp) -
      (T.h / T.b) ^ 3 * θ * ((T.PsiHat2 Side.plus x n)⁻¹ *ᵥ Bp) (Sum.inl 2) *
        (T.eHatW x n ⬝ᵥ ((T.PsiHat1 Side.plus x n)⁻¹ *ᵥ T.OmegaHat Side.plus x n)) +
      ∑ j, (γ Side.plus j - γ Side.minus j) * ((T.GammaHat1 Side.plus x n)⁻¹ *ᵥ Sw j) 0 -
      ∑ j, (T.gammaHat Side.plus x n j - T.gammaHat Side.minus x n j) *
        ((T.h / T.b) ^ 3 * θ * ((T.GammaHat2 Side.plus x n)⁻¹ *ᵥ Bw j) 2) *
        ((T.GammaHat1 Side.plus x n)⁻¹ *ᵥ T.LambdaHat Side.plus x n) 0 := by
  have b1 : ∑ c, T.sHatP γ x n (Sum.inl c) * V (Sum.inl c) =
      T.eHatW x n ⬝ᵥ ((T.PsiHat1 Side.plus x n)⁻¹ *ᵥ Sp) := by
    rw [dotProduct_mulVec (T.eHatW x n) (T.PsiHat1 Side.plus x n)⁻¹ Sp]
    simp only [Tuning.sHatP, h1, dotProduct]
  have b2 : ∑ c, T.sHatP γ x n (Sum.inr (Sum.inl c)) * V (Sum.inr (Sum.inl c)) =
      -((T.h / T.b) ^ 3 * θ * ((T.PsiHat2 Side.plus x n)⁻¹ *ᵥ Bp) (Sum.inl 2) *
        (T.eHatW x n ⬝ᵥ ((T.PsiHat1 Side.plus x n)⁻¹ *ᵥ T.OmegaHat Side.plus x n))) := by
    simp only [Tuning.sHatP, h2]
    generalize T.eHatW x n ⬝ᵥ ((T.PsiHat1 Side.plus x n)⁻¹ *ᵥ T.OmegaHat Side.plus x n) = E
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have b3 : ∑ jk : Fin q × Fin 2, T.sHatP γ x n (Sum.inr (Sum.inr (Sum.inl jk))) *
      V (Sum.inr (Sum.inr (Sum.inl jk))) =
      ∑ j, (γ Side.plus j - γ Side.minus j) * ((T.GammaHat1 Side.plus x n)⁻¹ *ᵥ Sw j) 0 := by
    rw [Fintype.sum_prod_type]
    simp only [Tuning.sHatP, h3, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have b4 : ∑ jk : Fin q × Fin 3, T.sHatP γ x n (Sum.inr (Sum.inr (Sum.inr jk))) *
      V (Sum.inr (Sum.inr (Sum.inr jk))) =
      -∑ j, (T.gammaHat Side.plus x n j - T.gammaHat Side.minus x n j) *
        ((T.h / T.b) ^ 3 * θ * ((T.GammaHat2 Side.plus x n)⁻¹ *ᵥ Bw j) 2) *
        ((T.GammaHat1 Side.plus x n)⁻¹ *ᵥ T.LambdaHat Side.plus x n) 0 := by
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Tuning.sHatP, h4]
    generalize ((T.GammaHat1 Side.plus x n)⁻¹ *ᵥ T.LambdaHat Side.plus x n) 0 = L
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hs : T.sHatP γ x n ⬝ᵥ V = ∑ c, T.sHatP γ x n (Sum.inl c) * V (Sum.inl c) +
      (∑ c, T.sHatP γ x n (Sum.inr (Sum.inl c)) * V (Sum.inr (Sum.inl c)) +
      (∑ jk : Fin q × Fin 2, T.sHatP γ x n (Sum.inr (Sum.inr (Sum.inl jk))) *
        V (Sum.inr (Sum.inr (Sum.inl jk))) +
      ∑ jk : Fin q × Fin 3, T.sHatP γ x n (Sum.inr (Sum.inr (Sum.inr jk))) *
        V (Sum.inr (Sum.inr (Sum.inr jk))))) := by
    simp only [dotProduct, Fintype.sum_sum_type]
  rw [hs, b1, b2, b3, b4]
  ring

/-- The `−`-score applied to a vector. -/
private theorem sMdot (T : Tuning) (x : ℕ → Obs q) (n : ℕ) (V : XIdxM q → ℝ)
    (Sm : Fin 2 ⊕ Fin q → ℝ) (Bm : Fin 3 ⊕ Fin q → ℝ) (θ : ℝ)
    (h1 : ∀ c, V (Sum.inl c) = Sm c) (h2 : ∀ c, V (Sum.inr c) = θ * Bm c) :
    T.sHatM x n ⬝ᵥ V =
      -(T.eHatW x n ⬝ᵥ ((T.PsiHat1 Side.minus x n)⁻¹ *ᵥ Sm)) +
      (T.h / T.b) ^ 3 * θ * ((T.PsiHat2 Side.minus x n)⁻¹ *ᵥ Bm) (Sum.inl 2) *
        (T.eHatW x n ⬝ᵥ ((T.PsiHat1 Side.minus x n)⁻¹ *ᵥ T.OmegaHat Side.minus x n)) := by
  have b1 : ∑ c, T.sHatM x n (Sum.inl c) * V (Sum.inl c) =
      -(T.eHatW x n ⬝ᵥ ((T.PsiHat1 Side.minus x n)⁻¹ *ᵥ Sm)) := by
    rw [dotProduct_mulVec (T.eHatW x n) (T.PsiHat1 Side.minus x n)⁻¹ Sm]
    simp only [Tuning.sHatM, h1, dotProduct, neg_mul, Finset.sum_neg_distrib]
  have b2 : ∑ c, T.sHatM x n (Sum.inr c) * V (Sum.inr c) =
      (T.h / T.b) ^ 3 * θ * ((T.PsiHat2 Side.minus x n)⁻¹ *ᵥ Bm) (Sum.inl 2) *
        (T.eHatW x n ⬝ᵥ ((T.PsiHat1 Side.minus x n)⁻¹ *ᵥ T.OmegaHat Side.minus x n)) := by
    simp only [Tuning.sHatM, h2]
    generalize T.eHatW x n ⬝ᵥ ((T.PsiHat1 Side.minus x n)⁻¹ *ᵥ T.OmegaHat Side.minus x n) = E
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  have hs : T.sHatM x n ⬝ᵥ V = ∑ c, T.sHatM x n (Sum.inl c) * V (Sum.inl c) +
      ∑ c, T.sHatM x n (Sum.inr c) * V (Sum.inr c) := by
    simp only [dotProduct, Fintype.sum_sum_type]
  rw [hs, b1, b2]

/-- A score coordinate is `bw · ω · u^k · z · ε` (symmetric kernel). -/
private theorem scWt (T : Tuning) (hK : ∀ u, T.K (-u) = T.K u) (s : Side) (c : Coord q)
    (ry : Obs q → ℝ) (rw : Fin q → Obs q → ℝ) (o : Obs q) (hbw : 0 < (if c.isB then T.b else T.h)) :
    T.scoreCoord s c ry rw o = (if c.isB then T.b else T.h) * T.wt s (if c.isB then T.b else T.h) o *
      ((o.D - T.dstar) / (if c.isB then T.b else T.h)) ^ c.pow *
      (match c.zIdx with | none => 1 | some j => o.Z j) *
      (match c.wRes with | none => ry o | some j => rw j o) := by
  unfold Tuning.scoreCoord Tuning.wt
  generalize (if c.isB then T.b else T.h) = bw at hbw ⊢
  have hk : T.K (|o.D - T.dstar| / bw) = T.K ((o.D - T.dstar) / bw) := by
    rw [← abs_of_pos hbw, ← abs_div, abs_of_pos hbw]
    rcases abs_cases ((o.D - T.dstar) / bw) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    exact hK _
  simp only [hk]
  field_simp
  rfl

/-- Scaling a block of the score sum. -/
private theorem sumBlock {ι κ : Type*} (F : Obs q → ι → ℝ) (G : Obs q → κ → ℝ) (φ : κ → ι) (a : ℝ)
    (hF : ∀ o c, F o (φ c) = a * G o c) (x : ℕ → Obs q) (n : ℕ) (N : ℝ) (c : κ) :
    (N⁻¹ • ∑ i ∈ Finset.range n, F (x i)) (φ c) = N⁻¹ * a * (∑ i ∈ Finset.range n, G (x i)) c := by
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hF, Finset.mul_sum, mul_assoc]

private theorem R1pow (T : Tuning) (o : Obs q) (k : Fin 2) :
    T.R1 o k = ((o.D - T.dstar) / T.h) ^ k.val := by
  fin_cases k <;> simp [Tuning.R1]

private theorem R2pow (T : Tuning) (o : Obs q) (k : Fin 3) :
    T.R2 o k = ((o.D - T.dstar) / T.b) ^ k.val := by
  fin_cases k <;> simp [Tuning.R2]

private def cIV1 (c : Fin 2 ⊕ Fin q) : Coord q :=
  Sum.elim (fun k => ⟨false, k.val, none, none⟩) (fun j => ⟨false, 0, some j, none⟩) c

private def cIV2 (c : Fin 3 ⊕ Fin q) : Coord q :=
  Sum.elim (fun k => ⟨true, k.val, none, none⟩) (fun j => ⟨true, 0, some j, none⟩) c

private theorem cP1 (c : Fin 2 ⊕ Fin q) : coordP (Sum.inl c) = cIV1 c := by rcases c <;> rfl
private theorem cP2 (c : Fin 3 ⊕ Fin q) : coordP (Sum.inr (Sum.inl c)) = cIV2 c := by rcases c <;> rfl
private theorem cM1 (c : Fin 2 ⊕ Fin q) : coordM (Sum.inl c) = cIV1 c := by rcases c <;> rfl
private theorem cM2 (c : Fin 3 ⊕ Fin q) : coordM (Sum.inr c) = cIV2 c := by rcases c <;> rfl

private theorem xpIV1 (T : Tuning) (hK : ∀ u, T.K (-u) = T.K u) (hh : 0 < T.h) (O : Design q)
    (s : Side) (c : Fin 2 ⊕ Fin q) (ry : Obs q → ℝ) (rw : Fin q → Obs q → ℝ) (o : Obs q) :
    T.scoreCoord s (cIV1 c) ry rw o =
      T.h * ((T.wt s T.h o * ry o) • Sum.elim (T.R1 o) o.Z) c := by
  rcases c with k | j
  · rw [scWt T hK s _ ry rw o (by simpa [cIV1] using hh)]
    simp [R1pow, cIV1]; ring
  · rw [scWt T hK s _ ry rw o (by simpa [cIV1] using hh)]
    simp [cIV1]; ring

private theorem xpIV2 (T : Tuning) (hK : ∀ u, T.K (-u) = T.K u) (hb : 0 < T.b) (O : Design q)
    (s : Side) (c : Fin 3 ⊕ Fin q) (ry : Obs q → ℝ) (rw : Fin q → Obs q → ℝ) (o : Obs q) :
    T.scoreCoord s (cIV2 c) ry rw o =
      T.b * ((T.wt s T.b o * ry o) • Sum.elim (T.R2 o) o.Z) c := by
  rcases c with k | j
  · rw [scWt T hK s _ ry rw o (by simpa [cIV2] using hb)]
    simp [R2pow, cIV2]; ring
  · rw [scWt T hK s _ ry rw o (by simpa [cIV2] using hb)]
    simp [cIV2]; ring

private theorem xpW1 (T : Tuning) (hK : ∀ u, T.K (-u) = T.K u) (hh : 0 < T.h)
    (s : Side) (j : Fin q) (k : Fin 2) (ry : Obs q → ℝ) (rw : Fin q → Obs q → ℝ) (o : Obs q) :
    T.scoreCoord s (⟨false, k.val, none, some j⟩ : Coord q) ry rw o =
      T.h * ((T.wt s T.h o * rw j o) • T.R1 o) k := by
  rw [scWt T hK s _ ry rw o (by simpa using hh)]
  simp [R1pow]; ring

private theorem xpW2 (T : Tuning) (hK : ∀ u, T.K (-u) = T.K u) (hb : 0 < T.b)
    (s : Side) (j : Fin q) (k : Fin 3) (ry : Obs q → ℝ) (rw : Fin q → Obs q → ℝ) (o : Obs q) :
    T.scoreCoord s (⟨true, k.val, none, some j⟩ : Coord q) ry rw o =
      T.b * ((T.wt s T.b o * rw j o) • T.R2 o) k := by
  rw [scWt T hK s _ ry rw o (by simpa using hb)]
  simp [R2pow]; ring

/-- The F.3 remainder vector (side `s`, centring `ν`, bias limit `c3`). -/
private def eF3 (T : Tuning) (O : Design q) (gs : ℝ → ℝ) (γs : Vec q) (s : Side) (x : ℕ → Obs q)
    (n : ℕ) (ν c3 : Fin 2 ⊕ Fin q → ℝ) : Fin 2 ⊕ Fin q → ℝ :=
  Real.sqrt (n * T.h) • (T.nuHat s x n - ν) -
    (T.PsiHat1 s x n)⁻¹ *ᵥ (Real.sqrt (T.h / n) • ∑ i ∈ Finset.range n,
      (T.wt s T.h (x i) * O.residY gs γs (x i)) • Sum.elim (T.R1 (x i)) (x i).Z) - c3

/-- The F.9 remainder vector. -/
private def eF9 (T : Tuning) (O : Design q) (gs : ℝ → ℝ) (γs : Vec q) (s : Side) (x : ℕ → Obs q)
    (n : ℕ) (c3 : Fin 2 ⊕ Fin q → ℝ) : Fin 2 ⊕ Fin q → ℝ :=
  (T.PsiHat1 s x n)⁻¹ *ᵥ (Real.sqrt (n * T.h) • T.etaHatIV s x n) -
    (Real.sqrt (n * T.h) * T.h ^ 2 * ((T.PsiHat2 s x n)⁻¹ *ᵥ (((n : ℝ) * T.b ^ 2)⁻¹ •
      ∑ i ∈ Finset.range n, (T.wt s T.b (x i) * O.residY gs γs (x i)) •
        Sum.elim (T.R2 (x i)) (x i).Z)) (Sum.inl 2)) • ((T.PsiHat1 s x n)⁻¹ *ᵥ T.OmegaHat s x n) - c3

/-- The F.4 remainder. -/
private def eF4 (T : Tuning) (O : Design q) (x : ℕ → Obs q) (n : ℕ) (j : Fin q) (κ : ℝ) : ℝ :=
  Real.sqrt (n * T.h) * (T.betaHatW0 Side.plus x n j - O.muW0 Side.plus j) -
    ((T.GammaHat1 Side.plus x n)⁻¹ *ᵥ (Real.sqrt (T.h / n) • ∑ i ∈ Finset.range n,
      (T.wt Side.plus T.h (x i) * O.residW j (x i)) • T.R1 (x i))) 0 - κ

/-- The F.10 remainder vector. -/
private def eF10 (T : Tuning) (O : Design q) (x : ℕ → Obs q) (n : ℕ) (j : Fin q) (κv : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  (T.GammaHat1 Side.plus x n)⁻¹ *ᵥ (Real.sqrt (n * T.h) • T.etaHatW Side.plus x n j) -
    (Real.sqrt (n * T.h) * T.h ^ 2 * ((T.GammaHat2 Side.plus x n)⁻¹ *ᵥ (((n : ℝ) * T.b ^ 2)⁻¹ •
      ∑ i ∈ Finset.range n, (T.wt Side.plus T.b (x i) * O.residW j (x i)) • T.R2 (x i))) 2) •
      ((T.GammaHat1 Side.plus x n)⁻¹ *ᵥ T.LambdaHat Side.plus x n) - κv

private theorem scal1 {n h : ℝ} (hn : 0 < n) (hh : 0 < h) :
    (Real.sqrt (n * h))⁻¹ * h = Real.sqrt (h / n) := by
  have e1 := Real.mul_self_sqrt hh.le
  have hsn := Real.sqrt_pos.mpr hn
  have hsh := Real.sqrt_pos.mpr hh
  rw [Real.sqrt_div hh.le, Real.sqrt_mul hn.le]
  field_simp
  linear_combination (-1:ℝ) * e1

private theorem scal2 {n h b : ℝ} (hn : 0 < n) (hh : 0 < h) (hb : 0 < b) :
    (h / b) ^ 3 * ((Real.sqrt (n * h))⁻¹ * b) = Real.sqrt (n * h) * h ^ 2 * (n * b ^ 2)⁻¹ := by
  have e1 := Real.mul_self_sqrt (mul_pos hn hh).le
  have hs := Real.sqrt_pos.mpr (mul_pos hn hh)
  have e2 := Real.mul_self_sqrt (mul_pos hh hn).le
  field_simp
  linear_combination (-1:ℝ) * e2

/-- The exact pointwise decomposition behind Corollary 2. -/
private theorem pointId (T : Tuning) (hK : ∀ u, T.K (-u) = T.K u) (hh : 0 < T.h) (hb : 0 < T.b)
    (O : Design q) (g : Side → ℝ → ℝ) (γ : Side → Vec q) (x : ℕ → Obs q) (n : ℕ) (hn : 0 < n)
    (c3p c3m : Fin 2 ⊕ Fin q → ℝ) (κv : Fin q → Fin 2 → ℝ) :
    Real.sqrt (n * T.h) * (T.tauHatRbc x n - O.tauPdd g γ) -
        (T.sHatP γ x n ⬝ᵥ ((Real.sqrt (n * T.h))⁻¹ • ∑ i ∈ Finset.range n, O.XP T g γ (x i)) +
          T.sHatM x n ⬝ᵥ ((Real.sqrt (n * T.h))⁻¹ • ∑ i ∈ Finset.range n, O.XM T g γ (x i))) =
      T.eHatW x n ⬝ᵥ eF3 T O (g Side.plus) (γ Side.plus) Side.plus x n
          (Design.nuPlus T.h (g Side.plus) (γ Side.plus)) c3p -
        T.eHatW x n ⬝ᵥ eF9 T O (g Side.plus) (γ Side.plus) Side.plus x n c3p -
        T.eHatW x n ⬝ᵥ eF3 T O (g Side.minus) (γ Side.minus) Side.minus x n
          (Sum.elim ![gDer Side.minus (g Side.minus) 0, T.h * gDer Side.minus (g Side.minus) 1]
            (γ Side.minus)) c3m +
        T.eHatW x n ⬝ᵥ eF9 T O (g Side.minus) (γ Side.minus) Side.minus x n c3m +
        ∑ j, ((γ Side.plus j - γ Side.minus j) * eF4 T O x n j (κv j 0) -
          (T.gammaHat Side.plus x n j - T.gammaHat Side.minus x n j) * eF10 T O x n j (κv j) 0 +
          ((γ Side.plus j - γ Side.minus j) -
            (T.gammaHat Side.plus x n j - T.gammaHat Side.minus x n j)) * κv j 0) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN1 := scal1 hn' hh
  have hθ := scal2 hn' hh hb
  set N := Real.sqrt (n * T.h) with hN
  have hnu : Design.nuPlus T.h (g Side.plus) (γ Side.plus) =
      Sum.elim ![gDer Side.plus (g Side.plus) 0, T.h * gDer Side.plus (g Side.plus) 1] (γ Side.plus) := rfl
  rw [rbcDecomp T x n O g γ N T.h]
  rw [sPdot T x n γ _
    (Real.sqrt (T.h / n) • ∑ i ∈ Finset.range n,
      (T.wt Side.plus T.h (x i) * O.residY (g Side.plus) (γ Side.plus) (x i)) • Sum.elim (T.R1 (x i)) (x i).Z)
    (∑ i ∈ Finset.range n,
      (T.wt Side.plus T.b (x i) * O.residY (g Side.plus) (γ Side.plus) (x i)) • Sum.elim (T.R2 (x i)) (x i).Z)
    (fun j => Real.sqrt (T.h / n) • ∑ i ∈ Finset.range n,
      (T.wt Side.plus T.h (x i) * O.residW j (x i)) • T.R1 (x i))
    (fun j => ∑ i ∈ Finset.range n, (T.wt Side.plus T.b (x i) * O.residW j (x i)) • T.R2 (x i))
    (N⁻¹ * T.b)]
  rotate_left
  · intro c
    rw [sumBlock (O.XP T g γ) _ Sum.inl T.h (fun o c => by
      simp only [Design.XP]; rw [cP1]; exact xpIV1 T hK hh O _ c _ _ o) x n N c, hN1]
    simp only [Pi.smul_apply, smul_eq_mul]
  · intro c
    rw [sumBlock (O.XP T g γ) _ (fun c => Sum.inr (Sum.inl c)) T.b (fun o c => by
      simp only [Design.XP]; rw [cP2]; exact xpIV2 T hK hb O _ c _ _ o) x n N c]
  · intro j k
    rw [sumBlock (O.XP T g γ) _ (fun k => Sum.inr (Sum.inr (Sum.inl (j, k)))) T.h (fun o k =>
      xpW1 T hK hh Side.plus j k _ _ o) x n N k, hN1]
    simp only [Pi.smul_apply, smul_eq_mul]
  · intro j k
    rw [sumBlock (O.XP T g γ) _ (fun k => Sum.inr (Sum.inr (Sum.inr (j, k)))) T.b (fun o k =>
      xpW2 T hK hb Side.plus j k _ _ o) x n N k]
  rw [sMdot T x n _
    (Real.sqrt (T.h / n) • ∑ i ∈ Finset.range n,
      (T.wt Side.minus T.h (x i) * O.residY (g Side.minus) (γ Side.minus) (x i)) • Sum.elim (T.R1 (x i)) (x i).Z)
    (∑ i ∈ Finset.range n,
      (T.wt Side.minus T.b (x i) * O.residY (g Side.minus) (γ Side.minus) (x i)) • Sum.elim (T.R2 (x i)) (x i).Z)
    (N⁻¹ * T.b)]
  rotate_left
  · intro c
    rw [sumBlock (O.XM T g γ) _ Sum.inl T.h (fun o c => by
      simp only [Design.XM]; rw [cM1]; exact xpIV1 T hK hh O _ c _ _ o) x n N c, hN1]
    simp only [Pi.smul_apply, smul_eq_mul]
  · intro c
    rw [sumBlock (O.XM T g γ) _ Sum.inr T.b (fun o c => by
      simp only [Design.XM]; rw [cM2]; exact xpIV2 T hK hb O _ c _ _ o) x n N c]
  rw [hθ]
  have hs : ∑ j, ((γ Side.plus j - γ Side.minus j) * eF4 T O x n j (κv j 0) -
          (T.gammaHat Side.plus x n j - T.gammaHat Side.minus x n j) * eF10 T O x n j (κv j) 0 +
          ((γ Side.plus j - γ Side.minus j) -
            (T.gammaHat Side.plus x n j - T.gammaHat Side.minus x n j)) * κv j 0) =
      ∑ j, ((γ Side.plus j - γ Side.minus j) * (N * (T.betaHatW0 Side.plus x n j - O.muW0 Side.plus j)) -
        (T.gammaHat Side.plus x n j - T.gammaHat Side.minus x n j) *
          ((T.GammaHat1 Side.plus x n)⁻¹ *ᵥ (N • T.etaHatW Side.plus x n j)) 0) -
      ∑ j, (γ Side.plus j - γ Side.minus j) * ((T.GammaHat1 Side.plus x n)⁻¹ *ᵥ
        (Real.sqrt (T.h / n) • ∑ i ∈ Finset.range n,
          (T.wt Side.plus T.h (x i) * O.residW j (x i)) • T.R1 (x i))) 0 +
      ∑ j, (T.gammaHat Side.plus x n j - T.gammaHat Side.minus x n j) *
        (N * T.h ^ 2 * ((n:ℝ) * T.b ^ 2)⁻¹ * ((T.GammaHat2 Side.plus x n)⁻¹ *ᵥ
          ∑ i ∈ Finset.range n, (T.wt Side.plus T.b (x i) * O.residW j (x i)) • T.R2 (x i)) 2) *
        ((T.GammaHat1 Side.plus x n)⁻¹ *ᵥ T.LambdaHat Side.plus x n) 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [eF4, eF10, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_smul]
    ring
  rw [hs, hnu]
  simp only [eF3, eF9, dotProduct_sub, dotProduct_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

end Cor2Alg


private theorem tPi {α ι : Type*} {l : Filter α} (u : α → ι → ℝ) (u0 : ι → ℝ)
    (h : ∀ i, Tendsto (fun z => u z i) l (𝓝 (u0 i))) : Tendsto u l (𝓝 u0) := tendsto_pi_nhds.mpr h

section Cor2Final
variable {𝒰 Hy Hw Ha : Type*} [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw]
    [MeasurableSpace Ha] {M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha} {Zε : Set (Vec q)}
    {ch cb : ℝ} {g : Side → ℝ → ℝ} {γ : Side → Vec q}

private theorem limNu (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (hui : O.DesignUI ε)
    (s : Side) (hΨ : IsUnit (O.Psi1 K s).det) (hΓ : IsUnit (O.Gamma1 K s).det) (j : Fin q) :
    Tendsto (fun z : ℕ × Ω => (tuningAt K O.dstar ch cb z.1).gammaHat s (path X z.2) z.1 j)
      (probable P) (𝓝 (γ s j)) := by
  have h := tendsto_pi_nhds.mp
    (genLims hc hui (bwSeq ch) (bandwidth hc.ch_pos) (nhTop hc.ch_pos) s hΨ hΓ).2.1 (Sum.inr j)
  refine h.congr fun z => ?_
  simp only [Tuning.gammaHat]
  rw [eqNu]

private theorem limE (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (hui : O.DesignUI ε)
    (hΨ : IsUnit (O.Psi1 K Side.plus).det) (hΓ : IsUnit (O.Gamma1 K Side.plus).det) :
    Tendsto (fun z : ℕ × Ω => (tuningAt K O.dstar ch cb z.1).eHatW (path X z.2) z.1)
      (probable P) (𝓝 O.eW) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  rcases i with i | j
  · simp only [Tuning.eHatW, Design.eW, Sum.elim_inl]
    exact tendsto_const_nhds
  · simp only [Tuning.eHatW, Design.eW, Sum.elim_inr]
    refine ((genLims hc hui (bwSeq ch) (bandwidth hc.ch_pos) (nhTop hc.ch_pos) Side.plus hΨ
      hΓ).2.2.2.2 j).congr fun z => ?_
    rw [eqBw]

private theorem limF3p (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (hui : O.DesignUI ε)
    (hinv : IsUnit (O.Psi1 K Side.plus).det) :
    Tendsto (fun z : ℕ × Ω => eF3 (tuningAt K O.dstar ch cb z.1) O (g Side.plus) (γ Side.plus)
      Side.plus (path X z.2) z.1 (Design.nuPlus (bwSeq ch z.1) (g Side.plus) (γ Side.plus))
      ((O.Psi1 K Side.plus)⁻¹ *ᵥ O.etaIV K ch Side.plus (g Side.plus))) (probable P) (𝓝 0) := by
  apply tPi
  intro i
  exact (cp (f := fun n ω => eF3 (tuningAt K O.dstar ch cb n) O (g Side.plus) (γ Side.plus)
      Side.plus (path X ω) n (Design.nuPlus (bwSeq ch n) (g Side.plus) (γ Side.plus))
      ((O.Psi1 K Side.plus)⁻¹ *ᵥ O.etaIV K ch Side.plus (g Side.plus)) i)).mp
    (PlaceboDiscontinuity.lemma_F_3 M O P X ε Zε K ch cb g γ hc hui hinv i)

private theorem limF3m (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (hui : O.DesignUI ε)
    (hinv : IsUnit (O.Psi1 K Side.minus).det) :
    Tendsto (fun z : ℕ × Ω => eF3 (tuningAt K O.dstar ch cb z.1) O (g Side.minus) (γ Side.minus)
      Side.minus (path X z.2) z.1
      (Sum.elim ![gDer Side.minus (g Side.minus) 0, bwSeq ch z.1 * gDer Side.minus (g Side.minus) 1]
        (γ Side.minus))
      ((O.Psi1 K Side.minus)⁻¹ *ᵥ O.etaIV K ch Side.minus (g Side.minus))) (probable P) (𝓝 0) := by
  apply tPi
  intro i
  exact (cp (f := fun n ω => eF3 (tuningAt K O.dstar ch cb n) O (g Side.minus) (γ Side.minus)
      Side.minus (path X ω) n
      (Sum.elim ![gDer Side.minus (g Side.minus) 0, bwSeq ch n * gDer Side.minus (g Side.minus) 1]
        (γ Side.minus))
      ((O.Psi1 K Side.minus)⁻¹ *ᵥ O.etaIV K ch Side.minus (g Side.minus)) i)).mp
    (PlaceboDiscontinuity.lemma_F_3_minus M O P X ε Zε K ch cb g γ hc hui hinv i)

private theorem limF9p (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (hui : O.DesignUI ε)
    (hinv : IsUnit (O.Psi1 K Side.plus).det ∧ IsUnit (O.Psi2 K Side.plus).det) :
    Tendsto (fun z : ℕ × Ω => eF9 (tuningAt K O.dstar ch cb z.1) O (g Side.plus) (γ Side.plus)
      Side.plus (path X z.2) z.1
      ((O.Psi1 K Side.plus)⁻¹ *ᵥ O.etaIV K ch Side.plus (g Side.plus))) (probable P) (𝓝 0) := by
  apply tPi
  intro i
  exact (cp (f := fun n ω => eF9 (tuningAt K O.dstar ch cb n) O (g Side.plus) (γ Side.plus)
      Side.plus (path X ω) n
      ((O.Psi1 K Side.plus)⁻¹ *ᵥ O.etaIV K ch Side.plus (g Side.plus)) i)).mp
    (PlaceboDiscontinuity.lemma_F_9 M O P X ε Zε K ch cb g γ hc hui hinv i)

private theorem limF9m (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (hui : O.DesignUI ε)
    (hinv : IsUnit (O.Psi1 K Side.minus).det ∧ IsUnit (O.Psi2 K Side.minus).det) :
    Tendsto (fun z : ℕ × Ω => eF9 (tuningAt K O.dstar ch cb z.1) O (g Side.minus) (γ Side.minus)
      Side.minus (path X z.2) z.1
      ((O.Psi1 K Side.minus)⁻¹ *ᵥ O.etaIV K ch Side.minus (g Side.minus))) (probable P) (𝓝 0) := by
  apply tPi
  intro i
  exact (cp (f := fun n ω => eF9 (tuningAt K O.dstar ch cb n) O (g Side.minus) (γ Side.minus)
      Side.minus (path X ω) n
      ((O.Psi1 K Side.minus)⁻¹ *ᵥ O.etaIV K ch Side.minus (g Side.minus)) i)).mp
    (PlaceboDiscontinuity.lemma_F_9_minus M O P X ε Zε K ch cb g γ hc hui hinv i)

private theorem limF4 (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hinv : IsUnit (O.Gamma1 K Side.plus).det) (j : Fin q) :
    Tendsto (fun z : ℕ × Ω => eF4 (tuningAt K O.dstar ch cb z.1) O (path X z.2) z.1 j
      (((O.Gamma1 K Side.plus)⁻¹ *ᵥ O.etaW K ch Side.plus j) 0)) (probable P) (𝓝 0) :=
  (cp (f := fun n ω => eF4 (tuningAt K O.dstar ch cb n) O (path X ω) n j
      (((O.Gamma1 K Side.plus)⁻¹ *ᵥ O.etaW K ch Side.plus j) 0))).mp
    (PlaceboDiscontinuity.lemma_F_4 M O P X ε Zε K ch cb g γ hc hinv j)

private theorem limF10 (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hinv : IsUnit (O.Gamma1 K Side.plus).det ∧ IsUnit (O.Gamma2 K Side.plus).det) (j : Fin q) :
    Tendsto (fun z : ℕ × Ω => eF10 (tuningAt K O.dstar ch cb z.1) O (path X z.2) z.1 j
      ((O.Gamma1 K Side.plus)⁻¹ *ᵥ O.etaW K ch Side.plus j) 0) (probable P) (𝓝 0) := by
  have h : Tendsto (fun z : ℕ × Ω => eF10 (tuningAt K O.dstar ch cb z.1) O (path X z.2) z.1 j
      ((O.Gamma1 K Side.plus)⁻¹ *ᵥ O.etaW K ch Side.plus j)) (probable P) (𝓝 0) := by
    apply tPi
    intro i
    exact (cp (f := fun n ω => eF10 (tuningAt K O.dstar ch cb n) O (path X ω) n j
      ((O.Gamma1 K Side.plus)⁻¹ *ᵥ O.etaW K ch Side.plus j) i)).mp
      (PlaceboDiscontinuity.lemma_F_10 M O P X ε Zε K ch cb g γ hc hinv j i)
  exact tendsto_pi_nhds.mp h 0

/-- The remainder of Corollary 2 tends to zero along the `probable` filter. -/
private theorem limRem (hc : Thm2Conditions M O P X ε Zε K ch cb g γ) (hui : O.DesignUI ε)
    (hinv : (∀ s : Side, IsUnit (O.Gamma1 K s).det ∧ IsUnit (O.Psi1 K s).det ∧
      IsUnit (O.Psi2 K s).det) ∧ IsUnit (O.Gamma2 K Side.plus).det) :
    Tendsto (fun z : ℕ × Ω =>
      (tuningAt K O.dstar ch cb z.1).eHatW (path X z.2) z.1 ⬝ᵥ eF3 (tuningAt K O.dstar ch cb z.1) O
          (g Side.plus) (γ Side.plus) Side.plus (path X z.2) z.1
          (Design.nuPlus (bwSeq ch z.1) (g Side.plus) (γ Side.plus))
          ((O.Psi1 K Side.plus)⁻¹ *ᵥ O.etaIV K ch Side.plus (g Side.plus)) -
        (tuningAt K O.dstar ch cb z.1).eHatW (path X z.2) z.1 ⬝ᵥ eF9 (tuningAt K O.dstar ch cb z.1) O
          (g Side.plus) (γ Side.plus) Side.plus (path X z.2) z.1
          ((O.Psi1 K Side.plus)⁻¹ *ᵥ O.etaIV K ch Side.plus (g Side.plus)) -
        (tuningAt K O.dstar ch cb z.1).eHatW (path X z.2) z.1 ⬝ᵥ eF3 (tuningAt K O.dstar ch cb z.1) O
          (g Side.minus) (γ Side.minus) Side.minus (path X z.2) z.1
          (Sum.elim ![gDer Side.minus (g Side.minus) 0, bwSeq ch z.1 * gDer Side.minus (g Side.minus) 1]
            (γ Side.minus))
          ((O.Psi1 K Side.minus)⁻¹ *ᵥ O.etaIV K ch Side.minus (g Side.minus)) +
        (tuningAt K O.dstar ch cb z.1).eHatW (path X z.2) z.1 ⬝ᵥ eF9 (tuningAt K O.dstar ch cb z.1) O
          (g Side.minus) (γ Side.minus) Side.minus (path X z.2) z.1
          ((O.Psi1 K Side.minus)⁻¹ *ᵥ O.etaIV K ch Side.minus (g Side.minus)) +
        ∑ j, ((γ Side.plus j - γ Side.minus j) * eF4 (tuningAt K O.dstar ch cb z.1) O (path X z.2) z.1 j
            (((O.Gamma1 K Side.plus)⁻¹ *ᵥ O.etaW K ch Side.plus j) 0) -
          ((tuningAt K O.dstar ch cb z.1).gammaHat Side.plus (path X z.2) z.1 j -
            (tuningAt K O.dstar ch cb z.1).gammaHat Side.minus (path X z.2) z.1 j) *
            eF10 (tuningAt K O.dstar ch cb z.1) O (path X z.2) z.1 j
              ((O.Gamma1 K Side.plus)⁻¹ *ᵥ O.etaW K ch Side.plus j) 0 +
          ((γ Side.plus j - γ Side.minus j) -
            ((tuningAt K O.dstar ch cb z.1).gammaHat Side.plus (path X z.2) z.1 j -
              (tuningAt K O.dstar ch cb z.1).gammaHat Side.minus (path X z.2) z.1 j)) *
            ((O.Gamma1 K Side.plus)⁻¹ *ᵥ O.etaW K ch Side.plus j) 0))
      (probable P) (𝓝 0) := by
  obtain ⟨h1, hG2⟩ := hinv
  have he := limE hc hui (h1 Side.plus).2.1 (h1 Side.plus).1
  have hd (j : Fin q) : Tendsto (fun z : ℕ × Ω =>
      (tuningAt K O.dstar ch cb z.1).gammaHat Side.plus (path X z.2) z.1 j -
        (tuningAt K O.dstar ch cb z.1).gammaHat Side.minus (path X z.2) z.1 j)
      (probable P) (𝓝 (γ Side.plus j - γ Side.minus j)) :=
    (limNu hc hui Side.plus (h1 Side.plus).2.1 (h1 Side.plus).1 j).sub
      (limNu hc hui Side.minus (h1 Side.minus).2.1 (h1 Side.minus).1 j)
  have hsum := tendsto_finset_sum (Finset.univ : Finset (Fin q)) fun j _ =>
    ((tendsto_const_nhds (x := γ Side.plus j - γ Side.minus j)).mul (limF4 hc (h1 Side.plus).1 j)).sub
      ((hd j).mul (limF10 hc ⟨(h1 Side.plus).1, hG2⟩ j)) |>.add
      ((tendsto_const_nhds (x := γ Side.plus j - γ Side.minus j)).sub (hd j) |>.mul
        (tendsto_const_nhds (x := ((O.Gamma1 K Side.plus)⁻¹ *ᵥ O.etaW K ch Side.plus j) 0)))
  have key := ((((tDot he (limF3p hc hui (h1 Side.plus).2.1)).sub
    (tDot he (limF9p hc hui ⟨(h1 Side.plus).2.1, (h1 Side.plus).2.2⟩))).sub
    (tDot he (limF3m hc hui (h1 Side.minus).2.1))).add
    (tDot he (limF9m hc hui ⟨(h1 Side.minus).2.1, (h1 Side.minus).2.2⟩))).add hsum
  have h0 : O.eW ⬝ᵥ 0 - O.eW ⬝ᵥ 0 - O.eW ⬝ᵥ 0 + O.eW ⬝ᵥ 0 +
      ∑ j : Fin q, ((γ Side.plus j - γ Side.minus j) * 0 - (γ Side.plus j - γ Side.minus j) * 0 +
        ((γ Side.plus j - γ Side.minus j) - (γ Side.plus j - γ Side.minus j)) *
          ((O.Gamma1 K Side.plus)⁻¹ *ᵥ O.etaW K ch Side.plus j) 0) = 0 := by simp
  rw [h0] at key
  exact key

end Cor2Final

theorem solution {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hui : O.DesignUI ε)
    (hinv : (∀ s : Side, IsUnit (O.Gamma1 K s).det ∧ IsUnit (O.Psi1 K s).det ∧
      IsUnit (O.Psi2 K s).det) ∧ IsUnit (O.Gamma2 K Side.plus).det) :
    ConvInProb P (fun n ω =>
        Real.sqrt (n * (bwSeq ch n)) * ((tuningAt K O.dstar ch cb n).tauHatRbc (path X ω) n - O.tauPdd g γ) -
          ((tuningAt K O.dstar ch cb n).sHatP γ (path X ω) n ⬝ᵥ
              ((Real.sqrt (n * (bwSeq ch n)))⁻¹ • ∑ i ∈ Finset.range n, O.XP (tuningAt K O.dstar ch cb n) g γ (X i ω)) +
            (tuningAt K O.dstar ch cb n).sHatM (path X ω) n ⬝ᵥ
              ((Real.sqrt (n * (bwSeq ch n)))⁻¹ • ∑ i ∈ Finset.range n, O.XM (tuningAt K O.dstar ch cb n) g γ (X i ω))))
      0 := by
  apply cp.mpr
  refine (limRem hc hui hinv).congr' ?_
  filter_upwards [highN.eventually (eventually_gt_atTop 0)] with z hz
  have hn : (0:ℝ) < z.1 := by exact_mod_cast hz
  have hh : 0 < (tuningAt K O.dstar ch cb z.1).h :=
    mul_pos hc.ch_pos (Real.rpow_pos_of_pos hn _)
  have hb : 0 < (tuningAt K O.dstar ch cb z.1).b :=
    mul_pos hc.cb_pos (Real.rpow_pos_of_pos hn _)
  exact (pointId (tuningAt K O.dstar ch cb z.1) (fun u => hc.a8.2.1 u) hh hb O g γ (path X z.2) z.1 hz
    ((O.Psi1 K Side.plus)⁻¹ *ᵥ O.etaIV K ch Side.plus (g Side.plus))
    ((O.Psi1 K Side.minus)⁻¹ *ᵥ O.etaIV K ch Side.minus (g Side.minus))
    (fun j => (O.Gamma1 K Side.plus)⁻¹ *ᵥ O.etaW K ch Side.plus j)).symm
