-- Prove2me | solution 1 for BulowKlemperer429.Bundling.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:29:15.310375+00:00
-- url     : https://prove2.me/submissions/ca20a0c8-b8ed-4262-8cd1-20dc363d96c7

import Mathlib
import Definitions.hex_10.hex_d1.Def_BulowKlemperer429_Bundling_Revenue
import Definitions.hex_11.hex_2d.Def_BulowKlemperer429_Bundling_Variation
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace BK_L32
open BulowKlemperer429.Bundling
section PartA
variable {g : ℝ → ℝ}
lemma slope_abs_le (hlip : LipschitzOnWith 1 g (Ici 0)) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |slope g x y| ≤ 1 := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rw [slope_def_field, abs_div]
  have h := hlip.dist_le_mul x hx y hy
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
  rw [div_le_one (abs_pos.2 (sub_ne_zero.2 hxy.symm)), abs_sub_comm (g y), abs_sub_comm y]
  exact h
lemma hasDeriv (hconc : ConcaveOn ℝ (Ici 0) g) (hlip : LipschitzOnWith 1 g (Ici 0))
    {x : ℝ} (hx : 0 ≤ x) : HasDerivWithinAt g (rightDeriv g x) (Ioi x) x := by
  have hanti : AntitoneOn (slope g x) (Ioo x (x+1)) :=
    (hconc.antitoneOn_slope_gt (mem_Ici.2 hx)).mono fun y hy =>
      ⟨mem_Ici.2 (hx.trans hy.1.le), hy.1⟩
  have hbdd : BddAbove (slope g x '' Ioo x (x+1)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (le_abs_self _).trans (slope_abs_le hlip hx (hx.trans hy.1.le))
  have ht := hanti.tendsto_nhdsWithin_Ioo_right ⟨x + 1/2, by constructor <;> linarith⟩ hbdd
  have hd : HasDerivWithinAt g (sSup (slope g x '' Ioo x (x+1))) (Ioi x) x :=
    (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)).2 ht
  have : rightDeriv g x = sSup (slope g x '' Ioo x (x+1)) :=
    hd.derivWithin (uniqueDiffWithinAt_Ioi x)
  rw [this]; exact hd
lemma rd_nonneg (hconc : ConcaveOn ℝ (Ici 0) g) (hlip : LipschitzOnWith 1 g (Ici 0))
    (hmono : MonotoneOn g (Ici 0)) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rightDeriv g x := by
  have hd := hasDeriv hconc hlip hx
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)).1 hd
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 (hmono (mem_Ici.2 hx) (mem_Ici.2 (hx.trans hy.le)) hy.le))
    (sub_nonneg.2 hy.le)
lemma rd_le_slope (hconc : ConcaveOn ℝ (Ici 0) g) (hlip : LipschitzOnWith 1 g (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : rightDeriv g b ≤ slope g a b := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hd := hasDeriv hconc hlip hb
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi b) (lt_irrefl b)).1 hd
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : b < y)
  have := hconc.antitoneOn_slope_gt (x := a) (mem_Ici.2 ha) (a := b) ⟨mem_Ici.2 hb, hab⟩
    (b := y) ⟨mem_Ici.2 (hb.trans hy.le), hab.trans hy⟩ hy.le
  have h3 : slope g b y ≤ slope g a y := by
    have := hconc.antitoneOn_slope_lt (x := y) (mem_Ici.2 (hb.trans hy.le)) (a := a)
      ⟨mem_Ici.2 ha, hab.trans hy⟩ (b := b) ⟨mem_Ici.2 hb, hy⟩ hab.le
    rwa [slope_comm g y a, slope_comm g y b] at this
  linarith
lemma rd_antitone (hconc : ConcaveOn ℝ (Ici 0) g) (hlip : LipschitzOnWith 1 g (Ici 0)) :
    AntitoneOn (rightDeriv g) (Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hab; · exact le_rfl
  refine (rd_le_slope hconc hlip ha hab).trans ?_
  have hd := hasDeriv hconc hlip (mem_Ici.1 ha)
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi a) (lt_irrefl a)).1 hd
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with y hy
  exact hconc.antitoneOn_slope_gt (mem_Ici.2 ha) ⟨mem_Ici.2 ((mem_Ici.1 ha).trans hy.1.le), hy.1⟩
    ⟨mem_Ici.2 (mem_Ici.1 hb), hab⟩ hy.2.le
noncomputable def D (g : ℝ → ℝ) (t : ℝ) : ℝ := rightDeriv g (max t 0)
lemma D_antitone (hconc : ConcaveOn ℝ (Ici 0) g) (hlip : LipschitzOnWith 1 g (Ici 0)) :
    Antitone (D g) := fun a b hab =>
  rd_antitone hconc hlip (mem_Ici.2 (le_max_right a 0)) (mem_Ici.2 (le_max_right b 0))
    (max_le_max hab le_rfl)
lemma D_eq {t : ℝ} (ht : 0 ≤ t) : D g t = rightDeriv g t := by simp [D, max_eq_left ht]
lemma D_nonneg (hconc : ConcaveOn ℝ (Ici 0) g) (hlip : LipschitzOnWith 1 g (Ici 0))
    (hmono : MonotoneOn g (Ici 0)) (t : ℝ) : 0 ≤ D g t :=
  rd_nonneg hconc hlip hmono (le_max_right t 0)
lemma D_measurable (hconc : ConcaveOn ℝ (Ici 0) g) (hlip : LipschitzOnWith 1 g (Ici 0)) :
    Measurable (D g) := (D_antitone hconc hlip).measurable
lemma ftc (hconc : ConcaveOn ℝ (Ici 0) g) (hlip : LipschitzOnWith 1 g (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ∫ t in a..b, D g t = g b - g a := by
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab ?_ ?_ ?_
  · exact hlip.continuousOn.mono fun t ht => mem_Ici.2 (ha.trans ht.1)
  · intro t ht
    rw [D_eq (ha.trans ht.1.le)]
    exact hasDeriv hconc hlip (ha.trans ht.1.le)
  · exact ((D_antitone hconc hlip).antitoneOn _).intervalIntegrable
lemma x_D_le (hconc : ConcaveOn ℝ (Ici 0) g) (hlip : LipschitzOnWith 1 g (Ici 0))
    {x : ℝ} (hx : 0 < x) : x * rightDeriv g x ≤ 2 * (g x - g (x/2)) := by
  have h := rd_le_slope hconc hlip (a := x/2) (b := x) (by positivity) (by linarith)
  rw [slope_def_field] at h
  have : x - x/2 = x/2 := by ring
  rw [this, le_div_iff₀ (by positivity)] at h
  linarith
end PartA
section PartD
variable (ν : Measure ℝ≥0)
lemma msGe (t : ℝ) : MeasurableSet {x : ℝ≥0 | t ≤ (x : ℝ)} :=
  measurableSet_le measurable_const measurable_coe_nnreal_real
lemma msGt (t : ℝ) : MeasurableSet {x : ℝ≥0 | t < (x : ℝ)} :=
  measurableSet_lt measurable_const measurable_coe_nnreal_real
noncomputable def sb (t : ℝ) : ℝ := ν.real {x : ℝ≥0 | t < (x : ℝ)}
set_option linter.unusedSectionVars false
variable [IsProbabilityMeasure ν]
lemma sb_anti : Antitone (sb ν) := fun a b hab =>
  measureReal_mono (fun x (hx : b < (x:ℝ)) => show a < (x:ℝ) from lt_of_le_of_lt hab hx)
lemma sb_le_one (t : ℝ) : sb ν t ≤ 1 := by
  unfold sb; exact (measureReal_mono (subset_univ _)).trans (by simp)
lemma sb_nonneg (t : ℝ) : 0 ≤ sb ν t := measureReal_nonneg
lemma tq_nonneg (q : ℝ) : 0 ≤ tailQuantile ν q :=
  Real.sSup_nonneg fun _ h => h.1
lemma tq_set_bdd {q : ℝ} (hq : 0 < q) :
    BddAbove {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal q ≤ ν {x | t ≤ (x : ℝ)}} := by
  have hlim : Tendsto (fun n : ℕ => ν {x : ℝ≥0 | (n : ℝ) ≤ (x : ℝ)}) atTop
      (𝓝 (ν (⋂ n : ℕ, {x : ℝ≥0 | (n : ℝ) ≤ (x : ℝ)}))) := by
    refine tendsto_measure_iInter_atTop (fun n => (msGe (n:ℝ)).nullMeasurableSet) ?_
      ⟨0, measure_ne_top _ _⟩
    intro m n hmn x hx
    exact show ((m:ℕ):ℝ) ≤ (x:ℝ) from le_trans (by exact_mod_cast hmn) (show ((n:ℕ):ℝ) ≤ (x:ℝ) from hx)
  have hempty : (⋂ n : ℕ, {x : ℝ≥0 | (n : ℝ) ≤ (x : ℝ)}) = ∅ := by
    ext x; simp only [mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall,
      not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt (x : ℝ); exact ⟨n, hn⟩
  rw [hempty, measure_empty] at hlim
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal q := ENNReal.ofReal_pos.2 hq
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
  refine ⟨n, fun t ht => ?_⟩
  by_contra hlt
  push Not at hlt
  have : ν {x : ℝ≥0 | t ≤ (x : ℝ)} ≤ ν {x : ℝ≥0 | (n : ℝ) ≤ (x : ℝ)} :=
    measure_mono fun x (hx : t ≤ (x:ℝ)) => show (n:ℝ) ≤ x by linarith
  exact absurd (ht.2.trans this) (not_le.2 hn)
lemma le_tq {q s : ℝ} (hq : 0 < q) (hs : 0 ≤ s)
    (h : ENNReal.ofReal q ≤ ν {x | s ≤ (x : ℝ)}) : s ≤ tailQuantile ν q :=
  le_csSup (tq_set_bdd ν hq) ⟨hs, h⟩
lemma lt_tq {q t : ℝ} (hq1 : q ≤ 1) (ht : t < tailQuantile ν q) :
    q ≤ sb ν t := by
  have hne : ({t : ℝ | 0 ≤ t ∧ ENNReal.ofReal q ≤ ν {x | t ≤ (x : ℝ)}}).Nonempty := by
    refine ⟨0, le_rfl, ?_⟩
    have : {x : ℝ≥0 | (0:ℝ) ≤ (x : ℝ)} = univ := by ext x; simp
    rw [this, measure_univ]; exact ENNReal.ofReal_le_one.2 hq1
  obtain ⟨t', ⟨_, ht'⟩, htt'⟩ := exists_lt_of_lt_csSup hne ht
  have h2 : ν {x : ℝ≥0 | t' ≤ (x : ℝ)} ≤ ν {x : ℝ≥0 | t < (x : ℝ)} :=
    measure_mono fun x (hx : t' ≤ (x:ℝ)) => show t < (x:ℝ) by linarith
  have h3 := ht'.trans h2
  unfold sb
  rw [← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg, ofReal_measureReal (measure_ne_top _ _)]
  exact h3
lemma R_lower (hreg : IsRegular ν) {c q : ℝ} (hc : 0 < c) (hcq : c < q) (hq1 : q < 1) :
    revenueCurve ν c * ((1 - q) / (1 - c)) ≤ revenueCurve ν q := by
  have key : ∀ q'' ∈ Ioo q 1, revenueCurve ν c * ((q'' - q) / (q'' - c)) ≤ revenueCurve ν q := by
    intro q'' hq''
    have hcq'' : 0 < q'' - c := by linarith [hq''.1]
    have hmem1 : c ∈ Ioo (0:ℝ) 1 := ⟨hc, by linarith⟩
    have hmem2 : q'' ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hq''.1], hq''.2⟩
    have h := hreg.2 hmem1 hmem2
      (show (0:ℝ) ≤ (q'' - q) / (q'' - c) from div_nonneg (by linarith [hq''.1]) hcq''.le)
      (show (0:ℝ) ≤ (q - c) / (q'' - c) from div_nonneg (by linarith) hcq''.le)
      (by field_simp; ring)
    have hcomb : (q'' - q) / (q'' - c) * c + (q - c) / (q'' - c) * q'' = q := by
      field_simp; ring
    simp only [smul_eq_mul] at h
    rw [hcomb] at h
    have hR2 : 0 ≤ revenueCurve ν q'' :=
      mul_nonneg (by linarith [hq''.1]) (tq_nonneg ν q'')
    have : 0 ≤ (q - c) / (q'' - c) * revenueCurve ν q'' :=
      mul_nonneg (div_nonneg (by linarith) hcq''.le) hR2
    linarith
  have hlim : Tendsto (fun q'' : ℝ => revenueCurve ν c * ((q'' - q) / (q'' - c))) (𝓝[<] 1)
      (𝓝 (revenueCurve ν c * ((1 - q) / (1 - c)))) := by
    have hc1 : (1:ℝ) - c ≠ 0 := by linarith
    have : ContinuousAt (fun q'' : ℝ => revenueCurve ν c * ((q'' - q) / (q'' - c))) 1 := by
      refine continuousAt_const.mul (ContinuousAt.div ?_ ?_ hc1)
      · exact (continuous_id.sub continuous_const).continuousAt
      · exact (continuous_id.sub continuous_const).continuousAt
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hq1] with q'' hq''
  exact key q'' hq''
lemma sb_lower (hreg : IsRegular ν) {s t : ℝ} (ht0 : 0 ≤ t) (hts : t < s)
    (hc0 : 0 < ν.real {x | s ≤ (x : ℝ)}) (hc1 : ν.real {x | s ≤ (x : ℝ)} < 1) :
    s * ν.real {x | s ≤ (x : ℝ)} /
      (s * ν.real {x | s ≤ (x : ℝ)} + t * (1 - ν.real {x | s ≤ (x : ℝ)})) ≤ sb ν t := by
  set c := ν.real {x | s ≤ (x : ℝ)} with hc_def
  have hs : 0 < s := ht0.trans_lt hts
  have hA : 0 < s * c := mul_pos hs hc0
  have hden : 0 < s * c + t * (1 - c) := by nlinarith
  have hsbc : c ≤ sb ν t := measureReal_mono
    (fun x (hx : s ≤ (x:ℝ)) => show t < (x:ℝ) by linarith)
  apply le_of_forall_lt_imp_le_of_dense
  intro q' hq'
  rcases le_or_gt q' c with hqc | hqc
  · exact hqc.trans hsbc
  have hq'1 : q' < 1 := by
    refine hq'.trans_le ?_
    rw [div_le_one hden]; nlinarith
  have hR := R_lower ν hreg hc0 hqc hq'1
  have hvc : s ≤ tailQuantile ν c := by
    refine le_tq ν hc0 hs.le ?_
    rw [hc_def, ofReal_measureReal (measure_ne_top _ _)]
  have hRc : s * c ≤ revenueCurve ν c := by
    unfold revenueCurve; nlinarith
  have hq'pos : 0 < q' := hc0.trans hqc
  have hlt : q' * t < revenueCurve ν q' := by
    have h1 : q' * (s * c + t * (1 - c)) < s * c := by
      rwa [lt_div_iff₀ hden] at hq'
    have h2 : s * c * ((1 - q') / (1 - c)) ≤ revenueCurve ν q' := by
      refine le_trans ?_ hR
      exact mul_le_mul_of_nonneg_right hRc (div_nonneg (by linarith) (by linarith))
    have h3 : q' * t < s * c * ((1 - q') / (1 - c)) := by
      rw [mul_div_assoc', lt_div_iff₀ (by linarith)]
      nlinarith
    linarith
  have hv : t < tailQuantile ν q' := by
    unfold revenueCurve at hlt
    by_contra hh; push Not at hh
    nlinarith
  exact lt_tq ν hq'1.le hv
lemma integral_rat {s c : ℝ} (hs : 0 < s) (hc0 : 0 < c) (hc1 : c < 1) :
    ∫ t in Ico 0 s, (s * c / (s * c + t * (1 - c))) ^ 2 = s * c := by
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hs.le]
  have hB : 0 < 1 - c := by linarith
  have hA : 0 < s * c := mul_pos hs hc0
  have hpos : ∀ t ∈ uIcc 0 s, 0 < s * c + t * (1 - c) := by
    intro t ht
    rw [uIcc_of_le hs.le] at ht
    nlinarith [ht.1]
  have hderiv : ∀ t ∈ uIcc 0 s, HasDerivAt
      (fun t => -((s * c) ^ 2 / (1 - c)) * (s * c + t * (1 - c))⁻¹)
      ((s * c / (s * c + t * (1 - c))) ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => s * c + t * (1 - c)) (1 - c) t := by
      simpa using ((hasDerivAt_id t).mul_const (1 - c)).const_add (s * c)
    have h2 := (h1.inv (hpos t ht).ne').const_mul (-((s * c) ^ 2 / (1 - c)))
    have hp := (hpos t ht).ne'
    have hb := hB.ne'
    have e : -((s * c) ^ 2 / (1 - c)) * (-(1 - c) / (s * c + t * (1 - c)) ^ 2) =
        (s * c / (s * c + t * (1 - c))) ^ 2 := by
      field_simp
    exact h2.congr_deriv e
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · have h1 : s * c + s * (1 - c) = s := by ring
    rw [h1]
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.pow (ContinuousOn.div continuousOn_const ?_ fun t ht => (hpos t ht).ne') 2
    fun_prop
lemma sb_meas : Measurable (sb ν) := (sb_anti ν).measurable
lemma intOn_sb_sq (s : ℝ) : IntegrableOn (fun t => sb ν t ^ 2) (Ico 0 s) := by
  refine (integrableOn_const (C := (1:ℝ)) (by simp)).mono' ((sb_meas ν).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := sb_le_one ν t; have := sb_nonneg ν t; nlinarith
lemma key_ineq (hreg : IsRegular ν) {s : ℝ} (hs : 0 ≤ s) :
    s * ν.real {x | s ≤ (x : ℝ)} ≤ ∫ t in Ico 0 s, sb ν t ^ 2 := by
  set c := ν.real {x | s ≤ (x : ℝ)} with hc_def
  have hc0 : 0 ≤ c := measureReal_nonneg
  have hc1 : c ≤ 1 := (measureReal_mono (subset_univ _)).trans (by simp)
  have hint0 : 0 ≤ ∫ t in Ico 0 s, sb ν t ^ 2 := setIntegral_nonneg measurableSet_Ico
    fun t _ => sq_nonneg _
  rcases eq_or_lt_of_le hs with hs0 | hspos
  · rw [← hs0]; simpa using hint0
  rcases eq_or_lt_of_le hc0 with hc0' | hcpos
  · rw [← hc0']; simpa using hint0
  have hsbc : ∀ t < s, c ≤ sb ν t := fun t hts => measureReal_mono
    (fun x (hx : s ≤ (x:ℝ)) => show t < (x:ℝ) by linarith)
  rcases eq_or_lt_of_le hc1 with hc1' | hclt
  · 
    have : ∫ t in Ico 0 s, (1:ℝ) ≤ ∫ t in Ico 0 s, sb ν t ^ 2 := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) (intOn_sb_sq ν s)
        measurableSet_Ico fun t ht => ?_
      have := hsbc t ht.2; rw [hc1'] at this; nlinarith
    rw [setIntegral_const] at this
    simp only [Real.volume_real_Ico, sub_zero, smul_eq_mul, mul_one] at this
    rw [hc1', mul_one]; simpa [max_eq_left hs] using this
  · rw [← integral_rat hspos hcpos hclt]
    refine setIntegral_mono_on ?_ (intOn_sb_sq ν s) measurableSet_Ico fun t ht => ?_
    · refine ContinuousOn.integrableOn_Icc (a := 0) (b := s) ?_ |>.mono_set Ico_subset_Icc_self
      refine ContinuousOn.pow (ContinuousOn.div continuousOn_const ?_ fun t ht => ?_) 2
      · fun_prop
      · have : 0 < s * c + t * (1 - c) := by nlinarith [ht.1]
        exact this.ne'
    · have hl := sb_lower ν hreg ht.1 ht.2 hcpos hclt
      have h0 : 0 ≤ s * c / (s * c + t * (1 - c)) :=
        div_nonneg (by positivity) (by nlinarith [ht.1])
      exact pow_le_pow_left₀ h0 hl 2
lemma tonelli_seg (s : ℝ) :
    ∫⁻ t in Ico 0 s, ν {x | t < (x : ℝ) ∧ (x : ℝ) < s} =
      ∫⁻ x, {x : ℝ≥0 | (x : ℝ) < s}.indicator (fun x => ENNReal.ofReal (x : ℝ)) x ∂ν := by
  have hE : MeasurableSet {p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ) ∧ (p.2 : ℝ) < s} :=
    (measurableSet_lt measurable_fst (measurable_coe_nnreal_real.comp measurable_snd)).inter
      (measurableSet_lt (measurable_coe_nnreal_real.comp measurable_snd) measurable_const)
  have h1 := Measure.prod_apply (μ := volume.restrict (Ico 0 s)) (ν := ν) hE
  have h2 := Measure.prod_apply_symm (μ := volume.restrict (Ico 0 s)) (ν := ν) hE
  rw [h1] at h2
  refine h2.trans (lintegral_congr fun x => ?_)
  by_cases hx : (x : ℝ) < s
  · rw [indicator_of_mem (show x ∈ {x : ℝ≥0 | (x:ℝ) < s} from hx),
      Measure.restrict_apply' measurableSet_Ico]
    have : (fun t => (t, x)) ⁻¹' {p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ) ∧ (p.2 : ℝ) < s} ∩ Ico 0 s
        = Ico 0 (x : ℝ) := by
      ext t; simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, mem_Ico]
      constructor
      · rintro ⟨⟨h1, _⟩, h3, _⟩; exact ⟨h3, h1⟩
      · rintro ⟨h3, h1⟩; exact ⟨⟨h1, hx⟩, h3, h1.trans hx⟩
    rw [this, Real.volume_Ico, sub_zero]
  · rw [indicator_of_notMem (show x ∉ {x : ℝ≥0 | (x:ℝ) < s} from hx)]
    have : (fun t => (t, x)) ⁻¹' {p : ℝ × ℝ≥0 | p.1 < (p.2 : ℝ) ∧ (p.2 : ℝ) < s} = ∅ := by
      ext t; simp only [mem_preimage, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      intro _ h; exact hx h
    rw [this, measure_empty]
lemma seg (hreg : IsRegular ν) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ t in Ico 0 s, ν {x | t < (x : ℝ)} * ν {x | (x : ℝ) ≤ t} ≤
      ∫⁻ x, {x : ℝ≥0 | (x : ℝ) < s}.indicator (fun x => ENNReal.ofReal (x : ℝ)) x ∂ν := by
  rw [← tonelli_seg]
  set c := ν.real {x | s ≤ (x : ℝ)} with hc_def
  have hL : ∀ t, ν {x | t < (x : ℝ)} * ν {x | (x : ℝ) ≤ t} =
      ENNReal.ofReal (sb ν t * (1 - sb ν t)) := by
    intro t
    have hcomp : {x : ℝ≥0 | (x : ℝ) ≤ t} = {x : ℝ≥0 | t < (x : ℝ)}ᶜ := by
      ext x; simp
    have h : ν.real {x : ℝ≥0 | (x : ℝ) ≤ t} = 1 - sb ν t := by
      rw [hcomp, measureReal_compl (msGt t)]; simp [sb]
    rw [ENNReal.ofReal_mul (sb_nonneg ν t), sb, ofReal_measureReal (measure_ne_top _ _),
      ← sb, ← h, ofReal_measureReal (measure_ne_top _ _)]
  have hR : ∀ t ∈ Ico 0 s, ν {x | t < (x : ℝ) ∧ (x : ℝ) < s} = ENNReal.ofReal (sb ν t - c) := by
    intro t ht
    have hset : {x : ℝ≥0 | t < (x : ℝ) ∧ (x : ℝ) < s} =
        {x : ℝ≥0 | t < (x : ℝ)} \ {x : ℝ≥0 | s ≤ (x : ℝ)} := by
      ext x; simp
    have hsub : {x : ℝ≥0 | s ≤ (x : ℝ)} ⊆ {x : ℝ≥0 | t < (x : ℝ)} :=
      fun x (hx : s ≤ (x:ℝ)) => show t < (x:ℝ) by linarith [ht.2]
    rw [← ofReal_measureReal (measure_ne_top _ _), hset, measureReal_sdiff hsub (msGe s)]
    rfl
  rw [lintegral_congr hL, setLIntegral_congr_fun measurableSet_Ico hR]
  have hsbi : IntegrableOn (fun t => sb ν t) (Ico 0 s) :=
    (integrableOn_const (C := (1:ℝ)) (by simp)).mono' (sb_meas ν).aestronglyMeasurable
      (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (sb_nonneg ν t)]; exact sb_le_one ν t)
  have hsq := intOn_sb_sq ν s
  have hf : IntegrableOn (fun t => sb ν t * (1 - sb ν t)) (Ico 0 s) := by
    have : (fun t => sb ν t * (1 - sb ν t)) = fun t => sb ν t - sb ν t ^ 2 := by
      ext t; ring
    rw [this]; exact hsbi.sub hsq
  have hh : IntegrableOn (fun t => sb ν t - c) (Ico 0 s) :=
    hsbi.sub (integrableOn_const (by simp))
  rw [← ofReal_integral_eq_lintegral_ofReal hf, ← ofReal_integral_eq_lintegral_ofReal hh]
  · apply ENNReal.ofReal_le_ofReal
    have key := key_ineq ν hreg hs
    have e1 : ∫ t in Ico 0 s, sb ν t * (1 - sb ν t) =
        (∫ t in Ico 0 s, sb ν t) - ∫ t in Ico 0 s, sb ν t ^ 2 := by
      have h3 := integral_sub hsbi hsq
      have h4 : ∫ t in Ico 0 s, sb ν t * (1 - sb ν t) = ∫ t in Ico 0 s, (sb ν t - sb ν t ^ 2) :=
        integral_congr_ae (ae_of_all _ fun t => by simp only; ring)
      exact h4.trans h3
    have e2 : ∫ t in Ico 0 s, (sb ν t - c) = (∫ t in Ico 0 s, sb ν t) - s * c := by
      have h5 := integral_sub hsbi (integrableOn_const (C := c) (by simp))
      have h6 : ∫ _ in Ico 0 s, c = s * c := by
        rw [setIntegral_const]; simp [max_eq_left hs]
      exact h5.trans (by rw [h6])
    rw [e1, e2]; linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have : c ≤ sb ν t := measureReal_mono
      (fun x (hx : s ≤ (x:ℝ)) => show t < (x:ℝ) by linarith [ht.2])
    show 0 ≤ sb ν t - c
    linarith
  · exact ae_of_all _ fun t => mul_nonneg (sb_nonneg ν t) (by linarith [sb_le_one ν t])
end PartD
section PartE
variable {g : ℝ → ℝ}
noncomputable def chi (t : ℝ) (x y : ℝ≥0) : ℝ≥0∞ :=
  (if t < (x:ℝ) then 1 else 0) * (if t < (y:ℝ) then 0 else 1) +
    (if t < (x:ℝ) then 0 else 1) * (if t < (y:ℝ) then 1 else 0)
lemma chi_comm (t : ℝ) (x y : ℝ≥0) : chi t x y = chi t y x := by
  unfold chi; ring
lemma chi_eq (t : ℝ) {x y : ℝ≥0} (hxy : (x:ℝ) ≤ y) :
    chi t x y = (Ico (x:ℝ) y).indicator (fun _ => (1:ℝ≥0∞)) t := by
  unfold chi
  by_cases h1 : t < (x:ℝ)
  · have h2 : t < (y:ℝ) := lt_of_lt_of_le h1 hxy
    have : t ∉ Ico (x:ℝ) y := fun h => absurd h.1 (not_le.2 h1)
    simp [h1, h2, this]
  · by_cases h2 : t < (y:ℝ)
    · have : t ∈ Ico (x:ℝ) y := ⟨not_lt.1 h1, h2⟩
      simp [h1, h2, this]
    · have : t ∉ Ico (x:ℝ) y := fun h => h2 h.2
      simp [h1, h2, this]
lemma abs_repr (hconc : ConcaveOn ℝ (Ici 0) g) (hlip : LipschitzOnWith 1 g (Ici 0))
    (hmono : MonotoneOn g (Ici 0)) (x y : ℝ≥0) :
    ENNReal.ofReal |g x - g y| = ∫⁻ t in Ici 0, ENNReal.ofReal (D g t) * chi t x y := by
  wlog hxy : (x:ℝ) ≤ y generalizing x y
  · rw [abs_sub_comm, this y x (le_of_not_ge hxy)]
    simp_rw [chi_comm _ x y]
  have hx0 : (0:ℝ) ≤ x := x.2
  have e1 : ∀ t, ENNReal.ofReal (D g t) * chi t x y =
      (Ico (x:ℝ) y).indicator (fun t => ENNReal.ofReal (D g t)) t := by
    intro t; rw [chi_eq t hxy]
    by_cases h : t ∈ Ico (x:ℝ) y <;> simp [h]
  simp_rw [e1]
  rw [lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    inter_eq_left.2 (fun t ht => mem_Ici.2 (hx0.trans ht.1))]
  have hint : IntegrableOn (D g) (Ico (x:ℝ) y) :=
    (((D_antitone hconc hlip).antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set
      Ico_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun t => D_nonneg hconc hlip hmono t)]
  congr 1
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hxy, ftc hconc hlip hx0 hxy]
  rw [abs_sub_comm, abs_of_nonneg]
  exact sub_nonneg.2 (hmono (mem_Ici.2 hx0) (mem_Ici.2 (hx0.trans hxy)) hxy)
lemma ite_meas_lt {α : Type*} [MeasurableSpace α] {f h : α → ℝ} (hf : Measurable f)
    (hh : Measurable h) (a b : ℝ≥0∞) :
    Measurable (fun q => if f q < h q then a else b) :=
  Measurable.ite (measurableSet_lt hf hh) measurable_const measurable_const
lemma chi_meas : Measurable (fun q : (ℝ≥0 × ℝ≥0) × ℝ => chi q.2 q.1.1 q.1.2) := by
  unfold chi
  have m1 : Measurable fun q : (ℝ≥0 × ℝ≥0) × ℝ => (q.1.1 : ℝ) :=
    measurable_coe_nnreal_real.comp measurable_fst.fst
  have m2 : Measurable fun q : (ℝ≥0 × ℝ≥0) × ℝ => (q.1.2 : ℝ) :=
    measurable_coe_nnreal_real.comp measurable_fst.snd
  exact (((ite_meas_lt measurable_snd m1 1 0).mul (ite_meas_lt measurable_snd m2 0 1))).add
    ((ite_meas_lt measurable_snd m1 0 1).mul (ite_meas_lt measurable_snd m2 1 0))
variable (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
lemma lint_ite1 (t : ℝ) : ∫⁻ x, (if t < (x:ℝ) then (1:ℝ≥0∞) else 0) ∂ν = ν {x | t < (x:ℝ)} := by
  rw [← lintegral_indicator_one (msGt t)]
  refine lintegral_congr fun x => ?_
  by_cases h : t < (x:ℝ) <;> simp [h, indicator]
lemma lint_ite2 (t : ℝ) : ∫⁻ x, (if t < (x:ℝ) then (0:ℝ≥0∞) else 1) ∂ν = ν {x | (x:ℝ) ≤ t} := by
  rw [← lintegral_indicator_one (msGe' t)]
  refine lintegral_congr fun x => ?_
  by_cases h : t < (x:ℝ)
  · have : ¬ (x:ℝ) ≤ t := not_le.2 h
    simp [h, indicator, this]
  · have : (x:ℝ) ≤ t := not_lt.1 h
    simp [h, indicator, this]
where msGe' (t : ℝ) : MeasurableSet {x : ℝ≥0 | (x : ℝ) ≤ t} :=
  measurableSet_le measurable_coe_nnreal_real measurable_const
lemma var_repr (hconc : ConcaveOn ℝ (Ici 0) g) (hlip : LipschitzOnWith 1 g (Ici 0))
    (hmono : MonotoneOn g (Ici 0)) :
    ∫⁻ p, ENNReal.ofReal |g p.1 - g p.2| ∂(ν.prod ν) =
      2 * ∫⁻ t in Ici 0, ENNReal.ofReal (D g t) * (ν {x | t < (x:ℝ)} * ν {x | (x:ℝ) ≤ t}) := by
  simp_rw [abs_repr hconc hlip hmono]
  rw [lintegral_lintegral_swap]
  · rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun t => ?_
    have hm : Measurable fun p : ℝ≥0 × ℝ≥0 => chi t p.1 p.2 :=
      chi_meas.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul _ hm]
    unfold chi
    rw [lintegral_add_left]
    · rw [lintegral_prod_mul (f := fun x : ℝ≥0 => if t < (x:ℝ) then (1:ℝ≥0∞) else 0)
          (g := fun x : ℝ≥0 => if t < (x:ℝ) then (0:ℝ≥0∞) else 1),
        lintegral_prod_mul (f := fun x : ℝ≥0 => if t < (x:ℝ) then (0:ℝ≥0∞) else 1)
          (g := fun x : ℝ≥0 => if t < (x:ℝ) then (1:ℝ≥0∞) else 0),
        lint_ite1, lint_ite2]
      · ring
      all_goals exact (ite_meas_lt measurable_const measurable_coe_nnreal_real _ _).aemeasurable
    · exact ((ite_meas_lt measurable_const (measurable_coe_nnreal_real.comp measurable_fst) 1 0).mul
        (ite_meas_lt measurable_const (measurable_coe_nnreal_real.comp measurable_snd) 0 1))
  · exact ((ENNReal.measurable_ofReal.comp ((D_measurable hconc hlip).comp measurable_snd)).mul
      chi_meas).aemeasurable
end PartE
section PartF
variable {g : ℝ → ℝ}
lemma ofReal_eq_lint (r : ℝ) :
    ENNReal.ofReal r = ∫⁻ θ in Ioi 0, (if θ < r then (1:ℝ≥0∞) else 0) := by
  have : (fun θ : ℝ => if θ < r then (1:ℝ≥0∞) else 0) = (Iio r).indicator 1 := by
    ext θ; by_cases h : θ < r <;> simp [h, indicator]
  rw [this, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
  have : Iio r ∩ Ioi 0 = Ioo 0 r := by ext θ; simp [and_comm]
  rw [this, Real.volume_Ioo, sub_zero]
variable (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
noncomputable def wt (t : ℝ) : ℝ≥0∞ := ν {x | t < (x:ℝ)} * ν {x | (x:ℝ) ≤ t}
lemma wt_meas : Measurable (wt ν) := by
  have h1 : Measurable fun t : ℝ => ν {x | t < (x:ℝ)} := by
    refine Antitone.measurable fun a b hab => measure_mono fun x (hx : b < (x:ℝ)) => ?_
    show a < (x:ℝ); linarith
  have h2 : Measurable fun t : ℝ => ν {x | (x:ℝ) ≤ t} := by
    refine Monotone.measurable fun a b hab => measure_mono fun x (hx : (x:ℝ) ≤ a) => ?_
    show (x:ℝ) ≤ b; linarith
  exact h1.mul h2
lemma K_swap (hconc : ConcaveOn ℝ (Ici 0) g) (hlip : LipschitzOnWith 1 g (Ici 0)) :
    ∫⁻ t in Ici 0, ENNReal.ofReal (D g t) * wt ν t =
      ∫⁻ θ in Ioi 0, ∫⁻ t in Ici 0, (if θ < D g t then (1:ℝ≥0∞) else 0) * wt ν t := by
  have e : ∀ t, ENNReal.ofReal (D g t) * wt ν t =
      ∫⁻ θ in Ioi 0, (if θ < D g t then (1:ℝ≥0∞) else 0) * wt ν t := by
    intro t
    rw [ofReal_eq_lint]
    exact (lintegral_mul_const _ (ite_meas_lt measurable_id measurable_const 1 0)).symm
  simp_rw [e]
  rw [lintegral_lintegral_swap]
  exact ((ite_meas_lt measurable_snd ((D_measurable hconc hlip).comp measurable_fst) 1 0).mul
    ((wt_meas ν).comp measurable_fst)).aemeasurable
lemma R_swap (hconc : ConcaveOn ℝ (Ici 0) g) (hlip : LipschitzOnWith 1 g (Ici 0)) :
    ∫⁻ x, ENNReal.ofReal (D g x) * ENNReal.ofReal (x:ℝ) ∂ν =
      ∫⁻ θ in Ioi 0, ∫⁻ x, (if θ < D g x then (1:ℝ≥0∞) else 0) * ENNReal.ofReal (x:ℝ) ∂ν := by
  have e : ∀ x : ℝ≥0, ENNReal.ofReal (D g x) * ENNReal.ofReal (x:ℝ) =
      ∫⁻ θ in Ioi 0, (if θ < D g x then (1:ℝ≥0∞) else 0) * ENNReal.ofReal (x:ℝ) := by
    intro x
    rw [ofReal_eq_lint (D g x)]
    exact (lintegral_mul_const _ (ite_meas_lt measurable_id measurable_const 1 0)).symm
  simp_rw [e]
  rw [lintegral_lintegral_swap]
  exact ((ite_meas_lt measurable_snd ((D_measurable hconc hlip).comp
    (measurable_coe_nnreal_real.comp measurable_fst)) 1 0).mul
    (ENNReal.measurable_ofReal.comp (measurable_coe_nnreal_real.comp measurable_fst))).aemeasurable
lemma D_bound (hconc : ConcaveOn ℝ (Ici 0) g) (hlip : LipschitzOnWith 1 g (Ici 0))
    {C : ℝ} (hC : ∀ x ∈ Ici (0:ℝ), |g x| ≤ C) {θ t : ℝ} (hθ : 0 < θ) (ht : θ < D g t) :
    t ≤ 2 * C / θ := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (mem_Ici.2 le_rfl))
  rcases le_or_gt t 0 with h | h
  · exact h.trans (by positivity)
  rw [D_eq h.le] at ht
  have hs := rd_le_slope hconc hlip (a := 0) (b := t) le_rfl h
  rw [slope_def_field, sub_zero] at hs
  have h1 := hC t (mem_Ici.2 h.le); have h2 := hC 0 (mem_Ici.2 le_rfl)
  rw [abs_le] at h1 h2
  rw [le_div_iff₀ hθ]
  have : θ < (g t - g 0) / t := ht.trans_le hs
  rw [lt_div_iff₀ h] at this
  nlinarith
lemma per_theta (hreg : IsRegular ν) (hconc : ConcaveOn ℝ (Ici 0) g)
    (hlip : LipschitzOnWith 1 g (Ici 0)) (hmono : MonotoneOn g (Ici 0))
    {C : ℝ} (hC : ∀ x ∈ Ici (0:ℝ), |g x| ≤ C) {θ : ℝ} (hθ : 0 < θ) :
    ∫⁻ t in Ici 0, (if θ < D g t then (1:ℝ≥0∞) else 0) * wt ν t ≤
      ∫⁻ x, (if θ < D g x then (1:ℝ≥0∞) else 0) * ENNReal.ofReal (x:ℝ) ∂ν := by
  have hanti := D_antitone hconc hlip
  by_cases h0 : θ < D g 0
  swap
  · have hz : ∫⁻ t in Ici 0, (if θ < D g t then (1:ℝ≥0∞) else 0) * wt ν t =
        ∫⁻ t in Ici (0:ℝ), (0:ℝ≥0∞) := by
      refine setLIntegral_congr_fun (measurableSet_Ici : MeasurableSet (Ici (0:ℝ))) fun t ht => ?_
      have : ¬ θ < D g t := fun h => h0 (h.trans_le (hanti (mem_Ici.1 ht)))
      simp [this]
    rw [hz, lintegral_zero]; exact bot_le
  set E := {t : ℝ | θ < D g t} with hE
  have hne : E.Nonempty := ⟨0, h0⟩
  have hbdd : BddAbove E := ⟨2 * C / θ, fun t ht => D_bound hconc hlip hC hθ ht⟩
  set s := sSup E with hs_def
  have hs0 : 0 ≤ s := le_csSup hbdd h0
  calc ∫⁻ t in Ici 0, (if θ < D g t then (1:ℝ≥0∞) else 0) * wt ν t
      ≤ ∫⁻ t in Ici 0, (Iic s).indicator (wt ν) t := by
        refine lintegral_mono fun t => ?_
        by_cases ht : θ < D g t
        · have : t ∈ Iic s := le_csSup hbdd ht
          simp [ht, this]
        · simp [ht]
    _ = ∫⁻ t in Ico 0 s, wt ν t := by
        rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
        have : Iic s ∩ Ici 0 = Icc 0 s := by ext t; simp [and_comm]
        rw [this]; exact setLIntegral_congr Ico_ae_eq_Icc.symm
    _ ≤ ∫⁻ x, {x : ℝ≥0 | (x : ℝ) < s}.indicator (fun x => ENNReal.ofReal (x : ℝ)) x ∂ν :=
        seg ν hreg hs0
    _ ≤ ∫⁻ x, (if θ < D g x then (1:ℝ≥0∞) else 0) * ENNReal.ofReal (x:ℝ) ∂ν := by
        refine lintegral_mono fun x => ?_
        by_cases hx : (x:ℝ) < s
        · obtain ⟨e, he, hxe⟩ := exists_lt_of_lt_csSup hne hx
          have : θ < D g x := lt_of_lt_of_le he (hanti hxe.le)
          simp [indicator, hx, this]
        · simp [indicator, hx]
lemma K_le_R (hreg : IsRegular ν) (hconc : ConcaveOn ℝ (Ici 0) g)
    (hlip : LipschitzOnWith 1 g (Ici 0)) (hmono : MonotoneOn g (Ici 0))
    {C : ℝ} (hC : ∀ x ∈ Ici (0:ℝ), |g x| ≤ C) :
    ∫⁻ t in Ici 0, ENNReal.ofReal (D g t) * wt ν t ≤
      ∫⁻ x, ENNReal.ofReal (D g x) * ENNReal.ofReal (x:ℝ) ∂ν := by
  rw [K_swap ν hconc hlip, R_swap ν hconc hlip]
  exact setLIntegral_mono' measurableSet_Ioi fun θ hθ =>
    per_theta ν hreg hconc hlip hmono hC (mem_Ioi.1 hθ)
end PartF
end BK_L32
open BulowKlemperer429.Bundling BK_L32 in
theorem solution (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hreg : IsRegular ν) (g : ℝ → ℝ)
    (hbounded : ∃ C : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), |g x| ≤ C)
    (hmono : MonotoneOn g (Set.Ici 0))
    (hconcave : ConcaveOn ℝ (Set.Ici 0) g)
    (hlip : LipschitzOnWith 1 g (Set.Ici 0)) :
    variation ν (fun x => g (x : ℝ)) ≤
      ∫ x : ℝ≥0, (x : ℝ) * rightDeriv g (x : ℝ) ∂ν ∧
    (∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (rightDeriv g x) (Set.Ioi x) x ∧
      0 ≤ rightDeriv g x) := by
  obtain ⟨C, hC⟩ := hbounded
  refine ⟨?_, fun x hx => ⟨hasDeriv hconcave hlip hx, rd_nonneg hconcave hlip hmono hx⟩⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (mem_Ici.2 le_rfl))
  have hgc : Continuous fun x : ℝ≥0 => g x :=
    hlip.continuousOn.comp_continuous NNReal.continuous_coe (fun x => mem_Ici.2 x.2)
  have hL : variation ν (fun x => g (x : ℝ)) =
      (∫⁻ t in Ici 0, ENNReal.ofReal (D g t) * wt ν t).toReal := by
    unfold variation
    have hm : AEStronglyMeasurable (fun z : ℝ≥0 × ℝ≥0 => |g z.1 - g z.2|) (ν.prod ν) :=
      ((hgc.comp continuous_fst).sub (hgc.comp continuous_snd)).abs.aestronglyMeasurable
    show (∫ z : ℝ≥0 × ℝ≥0, |g z.1 - g z.2| ∂(ν.prod ν)) / 2 = _
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => abs_nonneg _) hm]
    rw [var_repr ν hconcave hlip hmono, ENNReal.toReal_mul]
    simp only [ENNReal.toReal_ofNat]
    unfold wt
    ring
  have hRm : Measurable fun x : ℝ≥0 => (x : ℝ) * D g x :=
    measurable_coe_nnreal_real.mul ((D_measurable hconcave hlip).comp measurable_coe_nnreal_real)
  have hR : ∫ x : ℝ≥0, (x : ℝ) * rightDeriv g (x : ℝ) ∂ν =
      (∫⁻ x, ENNReal.ofReal (D g x) * ENNReal.ofReal (x:ℝ) ∂ν).toReal := by
    have e : (fun x : ℝ≥0 => (x : ℝ) * rightDeriv g (x : ℝ)) = fun x : ℝ≥0 => (x : ℝ) * D g x := by
      ext x; rw [D_eq (NNReal.coe_nonneg x)]
    rw [e, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => mul_nonneg x.2 (D_nonneg hconcave hlip hmono _))
      hRm.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg x), mul_comm]
  rw [hL, hR]
  refine ENNReal.toReal_mono ?_ (K_le_R ν hreg hconcave hlip hmono hC)
  refine ne_top_of_le_ne_top (b := ∫⁻ _ : ℝ≥0, ENNReal.ofReal (4 * C) ∂ν)
    (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top) ?_
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_mul (D_nonneg hconcave hlip hmono _)]
  apply ENNReal.ofReal_le_ofReal
  rcases eq_or_lt_of_le (show (0:ℝ) ≤ x from x.2) with h | h
  · rw [← h]; simp; linarith
  · rw [mul_comm, D_eq (NNReal.coe_nonneg x)]
    have := x_D_le hconcave hlip h
    have h1 := hC x (mem_Ici.2 x.2); have h2 := hC ((x:ℝ)/2) (mem_Ici.2 (by positivity))
    rw [abs_le] at h1 h2
    linarith
