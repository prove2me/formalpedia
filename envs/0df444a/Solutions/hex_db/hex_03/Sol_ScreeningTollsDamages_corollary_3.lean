-- Prove2me | solution 1 for ScreeningTollsDamages.corollary_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:57:31.210352+00:00
-- url     : https://prove2.me/submissions/242e2375-e50c-4730-b878-f98398575792

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech
import Theorems.hex_b1.hex_e9.Thm_ScreeningTollsDamages_Gen_undamaged_le
import Definitions.hex_10.hex_2a.Def_ScreeningTollsDamages_TollCostModel

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ScreeningTollsDamages.PERT
open ScreeningTollsDamages ScreeningTollsDamages.Mechanism

noncomputable def clampL (L x : ℝ) : ℝ := max 0 (min L x)

lemma clampL_le {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : clampL L x ≤ L := by
  unfold clampL; exact max_le hL (min_le_left _ _)

lemma clampL_nonneg (L x : ℝ) : 0 ≤ clampL L x := le_max_left _ _

lemma clampL_of_mem {L x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ L) : clampL L x = x := by
  unfold clampL; rw [min_eq_right h1, max_eq_right h0]

lemma clampL_lipschitz (L x y : ℝ) : |clampL L x - clampL L y| ≤ |x - y| := by
  unfold clampL
  have h1 := abs_max_sub_max_le_max (0:ℝ) (min L x) 0 (min L y)
  have h2 := abs_min_sub_min_le_max L x L y
  simp only [sub_self, abs_zero] at h1 h2
  have h3 : max 0 |min L x - min L y| = |min L x - min L y| := max_eq_right (abs_nonneg _)
  have h4 : max 0 |x - y| = |x - y| := max_eq_right (abs_nonneg _)
  rw [h3] at h1; rw [h4] at h2; linarith

lemma continuous_clampL (L : ℝ) : Continuous (clampL L) := by
  unfold clampL; fun_prop

lemma measurableSet_typeSquare (L : ℝ) : MeasurableSet (typeSquare L) :=
  measurableSet_Icc.prod measurableSet_Icc

lemma isCompact_typeSquare (L : ℝ) : IsCompact (typeSquare L) :=
  isCompact_Icc.prod isCompact_Icc

lemma volume_typeSquare_lt_top (L : ℝ) : volume (typeSquare L) < ∞ :=
  (isCompact_typeSquare L).measure_lt_top

lemma restrict_typeSquare (L : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (typeSquare L) =
      ((volume : Measure ℝ).restrict (Icc 0 L)).prod ((volume : Measure ℝ).restrict (Icc 0 L)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; rfl

theorem slice_rep {L : ℝ} (hL : 0 ≤ L) {w : ℝ × ℝ → ℝ} (hw : IntegrableOn w (typeSquare L))
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (lo hi : ℝ → ℝ)
    (hsand : ∀ a b, a ∈ Icc 0 L → b ∈ Icc 0 L →
      ((lo b < a ∧ a < hi b) → (a, b) ∈ E) ∧ ((a, b) ∈ E → lo b ≤ a ∧ a ≤ hi b)) :
    ∫ q in E ∩ typeSquare L, w q =
      ∫ b in Icc 0 L, ∫ a in Ioc (clampL L (lo b)) (clampL L (hi b)), w (a, b) := by
  rw [inter_comm, ← setIntegral_indicator hE, restrict_typeSquare]
  have hint : Integrable (E.indicator w)
      (((volume : Measure ℝ).restrict (Icc 0 L)).prod ((volume : Measure ℝ).restrict (Icc 0 L))) := by
    rw [← restrict_typeSquare]; exact hw.indicator hE
  rw [integral_prod_symm _ hint]
  refine setIntegral_congr_fun measurableSet_Icc (fun b hb => ?_)
  have hslice : (fun a => E.indicator w (a, b)) =
      ((fun a => (a, b)) ⁻¹' E).indicator (fun a => w (a, b)) := by
    ext a; rfl
  rw [hslice, setIntegral_indicator (measurable_prodMk_right hE)]
  apply setIntegral_congr_set
  have hfin : ({0, L, lo b, hi b} : Set ℝ).Finite := by
    simp only [Set.finite_insert, Set.finite_singleton]
  have hnull : volume ({0, L, lo b, hi b} : Set ℝ) = 0 := hfin.measure_zero _
  rw [eventuallyEq_set]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
  obtain ⟨ha0, haL, halo, hahi⟩ := ha
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_Ioc]
  unfold clampL
  constructor
  · rintro ⟨⟨h0, h1⟩, hE'⟩
    obtain ⟨_, h2⟩ := hsand a b ⟨h0, h1⟩ hb
    obtain ⟨h3, h4⟩ := h2 hE'
    have h3' : lo b < a := lt_of_le_of_ne h3 (Ne.symm halo)
    have h4' : a < hi b := lt_of_le_of_ne h4 hahi
    have h0' : 0 < a := lt_of_le_of_ne h0 (Ne.symm ha0)
    refine ⟨max_lt h0' (lt_of_le_of_lt (min_le_right _ _) h3'), ?_⟩
    exact le_max_of_le_right (le_min h1 h4'.le)
  · rintro ⟨h1, h2⟩
    have h0' : 0 < a := lt_of_le_of_lt (le_max_left _ _) h1
    have h2' : a ≤ min L (hi b) := by
      rcases le_max_iff.1 h2 with h | h
      · exact absurd h (not_le.2 h0')
      · exact h
    have haL' : a ≤ L := le_trans h2' (min_le_left _ _)
    have hahi' : a < hi b := lt_of_le_of_ne (le_trans h2' (min_le_right _ _)) hahi
    have hlo' : lo b < a := by
      have := lt_of_le_of_lt (le_max_right _ _) h1
      rcases min_lt_iff.1 this with h | h
      · exact absurd h (not_lt.2 haL')
      · exact h
    exact ⟨⟨h0'.le, haL'⟩, (hsand a b ⟨h0'.le, haL'⟩ hb).1 ⟨hlo', hahi'⟩⟩

section density
variable {L : ℝ} {g : ℝ → ℝ → ℝ}

lemma aemeas_density (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L)) :
    AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (g p.1 p.2)) (volume.restrict (typeSquare L)) :=
  ENNReal.measurable_ofReal.comp_aemeasurable (hg.aemeasurable (measurableSet_typeSquare L))

theorem density_apply (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    densityMeasure L g E = ENNReal.ofReal (∫ q in E ∩ typeSquare L, g q.1 q.2) := by
  rw [densityMeasure, withDensity_apply _ hE, Measure.restrict_restrict hE]
  have hint : IntegrableOn (fun p : ℝ × ℝ => g p.1 p.2) (E ∩ typeSquare L) :=
    (hg.integrableOn_compact (isCompact_typeSquare L)).mono_set inter_subset_right
  rw [ofReal_integral_eq_lintegral_ofReal hint]
  filter_upwards [ae_restrict_mem (hE.inter (measurableSet_typeSquare L))] with p hp
  exact hg0 p hp.2

theorem integral_density (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2) (F : ℝ × ℝ → ℝ) :
    ∫ q, F q ∂(densityMeasure L g) = ∫ q in typeSquare L, g q.1 q.2 * F q := by
  rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul₀ (aemeas_density hg)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine setIntegral_congr_fun (measurableSet_typeSquare L) (fun p hp => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hg0 p hp)]

theorem setIntegral_density (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2) {K : Set (ℝ × ℝ)} (hK : MeasurableSet K)
    (F : ℝ × ℝ → ℝ) :
    ∫ q in K, F q ∂(densityMeasure L g) = ∫ q in K ∩ typeSquare L, g q.1 q.2 * F q := by
  rw [densityMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
    ((aemeas_density hg).mono_measure Measure.restrict_le_self)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _ hK,
    Measure.restrict_restrict hK]
  refine setIntegral_congr_fun (hK.inter (measurableSet_typeSquare L)) (fun p hp => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hg0 p hp.2)]

end density

theorem null_graph (φ : ℝ → ℝ) (hφ : Measurable φ) :
    (volume : Measure (ℝ × ℝ)) {p | p.1 = φ p.2} = 0 := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 = φ p.2} :=
    measurableSet_eq_fun measurable_fst (hφ.comp measurable_snd)
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hs]
  have : ∀ y : ℝ, (volume : Measure ℝ) ((fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = φ p.2}) = 0 := by
    intro y
    have : (fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = φ p.2} = {φ y} := by ext x; simp
    rw [this]; exact measure_singleton _
  simp [this]

theorem null_vline (c : ℝ) : (volume : Measure (ℝ × ℝ)) {p | p.1 = c} = 0 :=
  null_graph (fun _ => c) measurable_const

theorem null_hline (c : ℝ) : (volume : Measure (ℝ × ℝ)) {p | p.2 = c} = 0 := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.2 = c} := measurableSet_eq_fun measurable_snd measurable_const
  rw [Measure.volume_eq_prod, Measure.prod_apply hs]
  have : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = c}) = 0 := by
    intro x
    have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.2 = c} = {c} := by ext y; simp
    rw [this]; exact measure_singleton _
  simp [this]

theorem null_diag (cA cB : ℝ) : (volume : Measure (ℝ × ℝ)) {p | p.1 - cA = p.2 - cB} = 0 := by
  have := null_graph (fun b => b - cB + cA) (by fun_prop)
  refine measure_mono_null (fun p hp => ?_) this
  simp only [Set.mem_ofPred_eq] at hp ⊢; linarith

theorem ae_interior (L : ℝ) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∈ typeSquare L → p ∈ Ioo 0 L ×ˢ Ioo 0 L := by
  have h := measure_union_null (measure_union_null (null_vline 0) (null_vline L))
    (measure_union_null (null_hline 0) (null_hline L))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with p hp hT
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hp
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hT
  exact ⟨⟨lt_of_le_of_ne a0 (Ne.symm h1), lt_of_le_of_ne a1 h2⟩,
    ⟨lt_of_le_of_ne b0 (Ne.symm h3), lt_of_le_of_ne b1 h4⟩⟩

theorem nonneg_of_interior {L : ℝ} (hL : 0 < L) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (typeSquare L)) (hpos : ∀ p ∈ Ioo 0 L ×ˢ Ioo 0 L, 0 ≤ F p) :
    ∀ p ∈ typeSquare L, 0 ≤ F p := by
  have hcl : IsClosed (typeSquare L ∩ F ⁻¹' Ici 0) :=
    hF.preimage_isClosed_of_isClosed ((isClosed_Icc).prod isClosed_Icc) isClosed_Ici
  have hsub : Ioo 0 L ×ˢ Ioo 0 L ⊆ typeSquare L ∩ F ⁻¹' Ici 0 := by
    intro p hp
    exact ⟨⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩, hpos p hp⟩
  have hclo : closure (Ioo 0 L ×ˢ Ioo 0 L) = typeSquare L := by
    rw [closure_prod_eq, closure_Ioo hL.ne, typeSquare]
  intro p hp
  rw [← hclo] at hp
  exact (hcl.closure_subset_iff.2 hsub hp).2

end ScreeningTollsDamages.PERT

open MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Asymptotics

namespace ScreeningTollsDamages.PERT

theorem clamp_hasDerivWithinAt {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivWithinAt f d (Ici 0) 0) (hL' : f 0 ≠ L) (h0 : f 0 = 0 → 0 ≤ d) :
    HasDerivWithinAt (fun ε => clampL L (f ε)) (if f 0 ∈ Ico 0 L then d else 0) (Ici 0) 0 := by
  have hc : Tendsto f (𝓝[Ici 0] 0) (𝓝 (f 0)) := hf.continuousWithinAt
  rcases lt_trichotomy (f 0) 0 with hneg | hzero | hpos
  · have hev : ∀ᶠ ε in 𝓝[Ici 0] 0, clampL L (f ε) = clampL L (f 0) := by
      filter_upwards [hc (Iio_mem_nhds hneg)] with ε hε
      have hε' : f ε < 0 := hε
      unfold clampL
      rw [max_eq_left (le_trans (min_le_right _ _) hε'.le),
        max_eq_left (le_trans (min_le_right _ _) hneg.le)]
    have : f 0 ∉ Ico 0 L := fun h => absurd h.1 (not_le.2 hneg)
    rw [if_neg this]
    exact (hasDerivWithinAt_const (0:ℝ) (Ici 0) (clampL L (f 0))).congr_of_eventuallyEq hev rfl
  · have hd := h0 hzero
    have hfL : f 0 < L := by linarith
    have hmem : f 0 ∈ Ico 0 L := ⟨hzero.ge, hfL⟩
    rw [if_pos hmem]
    have hev : ∀ᶠ ε in 𝓝[Ici 0] 0, clampL L (f ε) = max 0 (f ε) := by
      filter_upwards [hc (Iio_mem_nhds hfL)] with ε hε
      have hε' : f ε < L := hε
      unfold clampL; rw [min_eq_right hε'.le]
    have hmax : HasDerivWithinAt (fun ε => max 0 (f ε)) d (Ici 0) 0 := by
      rw [hasDerivWithinAt_iff_isLittleO] at hf ⊢
      refine IsBigO.trans_isLittleO ?_ hf
      refine IsBigO.of_bound 1 ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Set.mem_Ici] at hε
      simp only [hzero, max_self, sub_zero, smul_eq_mul, Real.norm_eq_abs, one_mul]
      have h1 : max 0 (ε * d) = ε * d := max_eq_right (mul_nonneg hε hd)
      have h2 := abs_max_sub_max_le_abs (f ε) (ε * d) 0
      rw [max_comm (f ε) 0, max_comm (ε * d) 0, h1] at h2
      exact h2
    have h00 : clampL L (f 0) = max 0 (f 0) := by
      unfold clampL; rw [hzero, min_eq_right hL.le]
    exact hmax.congr_of_eventuallyEq hev h00
  · rcases lt_or_gt_of_ne hL' with hlt | hgt
    · have hmem : f 0 ∈ Ico 0 L := ⟨hpos.le, hlt⟩
      rw [if_pos hmem]
      have hev : ∀ᶠ ε in 𝓝[Ici 0] 0, clampL L (f ε) = f ε := by
        filter_upwards [hc (Ioo_mem_nhds hpos hlt)] with ε hε
        exact clampL_of_mem hε.1.le hε.2.le
      exact hf.congr_of_eventuallyEq hev (clampL_of_mem hpos.le hlt.le)
    · have hev : ∀ᶠ ε in 𝓝[Ici 0] 0, clampL L (f ε) = clampL L (f 0) := by
        filter_upwards [hc (Ioi_mem_nhds hgt)] with ε hε
        have hε' : L < f ε := hε
        unfold clampL
        rw [min_eq_left hε'.le, min_eq_left hgt.le]
      have : f 0 ∉ Ico 0 L := fun h => absurd h.2 (not_lt.2 hgt.le)
      rw [if_neg this]
      exact (hasDerivWithinAt_const (0:ℝ) (Ici 0) (clampL L (f 0))).congr_of_eventuallyEq hev rfl

noncomputable def Gf (w : ℝ → ℝ → ℝ) (L x b : ℝ) : ℝ := ∫ a in clampL L x..L, w a b

theorem continuous_Gf {w : ℝ → ℝ → ℝ} (hw : Continuous (fun p : ℝ × ℝ => w p.1 p.2)) (L : ℝ) :
    Continuous (fun p : ℝ × ℝ => Gf w L p.1 p.2) := by
  have hprim : Continuous (fun p : ℝ × ℝ => ∫ a in (0:ℝ)..p.2, w a p.1) := by
    have : Continuous (Function.uncurry (fun (b a : ℝ) => w a b)) :=
      hw.comp continuous_swap
    exact intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) this
  have hfull : Continuous (fun p : ℝ × ℝ => ∫ a in (0:ℝ)..L, w a p.2) := by
    have : Continuous (Function.uncurry (fun (b a : ℝ) => w a b)) :=
      hw.comp continuous_swap
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      this 0 L).comp continuous_snd
  have hcl : Continuous (fun p : ℝ × ℝ => (p.2, clampL L p.1)) :=
    continuous_snd.prodMk ((continuous_clampL L).comp continuous_fst)
  have heq : (fun p : ℝ × ℝ => Gf w L p.1 p.2) =
      fun p => (∫ a in (0:ℝ)..L, w a p.2) - ∫ a in (0:ℝ)..(clampL L p.1), w a p.2 := by
    ext p
    unfold Gf
    have hi : ∀ x y : ℝ, IntervalIntegrable (fun a => w a p.2) volume x y := fun x y =>
      (hw.comp (continuous_id.prodMk continuous_const)).intervalIntegrable x y
    rw [intervalIntegral.integral_interval_sub_left (hi 0 L) (hi 0 (clampL L p.1))]
  rw [heq]
  exact hfull.sub (hprim.comp hcl)

theorem Gf_lip {w : ℝ → ℝ → ℝ} (hw : Continuous (fun p : ℝ × ℝ => w p.1 p.2)) {L : ℝ}
    (hL : 0 ≤ L) {Cw : ℝ} (hCw : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, |w a b| ≤ Cw) {b : ℝ}
    (hb : b ∈ Icc 0 L) (x y : ℝ) :
    |Gf w L x b - Gf w L y b| ≤ Cw * |clampL L x - clampL L y| := by
  unfold Gf
  have hi : ∀ x y : ℝ, IntervalIntegrable (fun a => w a b) volume x y := fun x y =>
    (hw.comp (continuous_id.prodMk continuous_const)).intervalIntegrable x y
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (clampL L x) (clampL L y)) (hi _ L),
    add_sub_cancel_right]
  have hbd : ∀ a ∈ Ι (clampL L x) (clampL L y), ‖w a b‖ ≤ Cw := by
    intro a ha
    rw [Real.norm_eq_abs]
    refine hCw a ⟨?_, ?_⟩ b hb
    · have := (Set.uIoc_subset_uIcc ha).1
      exact le_trans (le_min (clampL_nonneg L x) (clampL_nonneg L y)) this
    · have := (Set.uIoc_subset_uIcc ha).2
      exact le_trans this (max_le (clampL_le hL x) (clampL_le hL y))
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs] at this
  have hCw0 : 0 ≤ Cw := le_trans (abs_nonneg _) (hCw 0 ⟨le_rfl, hL⟩ b hb)
  rw [abs_sub_comm] at this; exact this

theorem Gf_hasDerivWithinAt {w : ℝ → ℝ → ℝ} (hw : Continuous (fun p : ℝ × ℝ => w p.1 p.2))
    {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ} {d : ℝ} (b : ℝ)
    (hf : HasDerivWithinAt f d (Ici 0) 0) (hL' : f 0 ≠ L) (h0 : f 0 = 0 → 0 ≤ d) :
    HasDerivWithinAt (fun ε => Gf w L (f ε) b)
      (if f 0 ∈ Ico 0 L then -(w (f 0) b * d) else 0) (Ici 0) 0 := by
  have hcont : Continuous (fun a => w a b) := hw.comp (continuous_id.prodMk continuous_const)
  have hK : ∀ u, HasDerivAt (fun u => ∫ a in u..L, w a b) (-w u b) u := fun u =>
    intervalIntegral.integral_hasDerivAt_left (hcont.intervalIntegrable _ _)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have := (hK (clampL L (f 0))).comp_hasDerivWithinAt 0 (clamp_hasDerivWithinAt hL hf hL' h0)
  have heq : (if f 0 ∈ Ico 0 L then -(w (f 0) b * d) else 0) =
      -w (clampL L (f 0)) b * (if f 0 ∈ Ico 0 L then d else 0) := by
    split_ifs with h
    · rw [clampL_of_mem h.1 h.2.le]; ring
    · simp
  rw [heq]; exact this

theorem slice_deriv {L : ℝ} (hL : 0 < L) {w : ℝ → ℝ → ℝ}
    (hw : Continuous (fun p : ℝ × ℝ => w p.1 p.2))
    (φ : ℝ → ℝ → ℝ) (d : ℝ → ℝ) (hφm : ∀ ε, Measurable (φ ε)) {ε0 C : ℝ} (hε0 : 0 < ε0)
    (hLip : ∀ ε ∈ Ioo 0 ε0, ∀ b ∈ Icc 0 L, |φ ε b - φ 0 b| ≤ C * ε)
    (hd : ∀ᵐ b, b ∈ Icc 0 L → HasDerivWithinAt (fun ε => φ ε b) (d b) (Ici 0) 0 ∧
      φ 0 b ≠ L ∧ (φ 0 b = 0 → 0 ≤ d b)) :
    Tendsto (fun ε => ((∫ b in (0:ℝ)..L, Gf w L (φ ε b) b) - ∫ b in (0:ℝ)..L, Gf w L (φ 0 b) b) / ε)
      (𝓝[>] 0)
      (𝓝 (∫ b in (0:ℝ)..L, if φ 0 b ∈ Ico 0 L then -(w (φ 0 b) b * d b) else 0)) := by
  obtain ⟨Cw, hCw⟩ : ∃ Cw, ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, |w a b| ≤ Cw := by
    obtain ⟨Cw, hC⟩ := (isCompact_typeSquare L).exists_bound_of_continuousOn hw.continuousOn
    exact ⟨Cw, fun a ha b hb => by simpa using hC (a, b) ⟨ha, hb⟩⟩
  have hCw0 : 0 ≤ Cw := le_trans (abs_nonneg _) (hCw 0 ⟨le_rfl, hL.le⟩ 0 ⟨le_rfl, hL.le⟩)
  have hGm : ∀ ε, Measurable (fun b => Gf w L (φ ε b) b) := fun ε =>
    (continuous_Gf hw L).measurable.comp ((hφm ε).prodMk measurable_id)
  have hIoc : Ι (0:ℝ) L = Ioc 0 L := uIoc_of_le hL.le
  have hGi : ∀ ε, IntervalIntegrable (fun b => Gf w L (φ ε b) b) volume 0 L := by
    intro ε
    refine (intervalIntegrable_const (c := Cw * L)).mono_fun' (hGm ε).aestronglyMeasurable ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall (fun b hb => ?_)
    rw [hIoc] at hb
    have hb' : b ∈ Icc 0 L := Ioc_subset_Icc_self hb
    have := Gf_lip hw hL.le hCw hb' (φ ε b) L
    have hGL : Gf w L L b = 0 := by
      unfold Gf; rw [clampL_of_mem hL.le le_rfl, intervalIntegral.integral_same]
    rw [hGL, sub_zero, clampL_of_mem hL.le le_rfl] at this
    rw [Real.norm_eq_abs]
    refine le_trans this (mul_le_mul_of_nonneg_left ?_ hCw0)
    have h1 := clampL_nonneg L (φ ε b)
    have h2 := clampL_le hL.le (φ ε b)
    rw [abs_le]; constructor <;> linarith
  have heq : (fun ε => ((∫ b in (0:ℝ)..L, Gf w L (φ ε b) b) - ∫ b in (0:ℝ)..L, Gf w L (φ 0 b) b) / ε)
      = fun ε => ∫ b in (0:ℝ)..L, (Gf w L (φ ε b) b - Gf w L (φ 0 b) b) / ε := by
    funext ε
    rw [← intervalIntegral.integral_sub (hGi ε) (hGi 0), intervalIntegral.integral_div]
  rw [heq]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => Cw * C) ?_ ?_
    intervalIntegrable_const ?_
  · exact Eventually.of_forall (fun ε => (((hGm ε).sub (hGm 0)).div_const ε).aestronglyMeasurable)
  · filter_upwards [Ioo_mem_nhdsGT hε0] with ε hε
    refine Eventually.of_forall (fun b hb => ?_)
    rw [hIoc] at hb
    have hb' : b ∈ Icc 0 L := Ioc_subset_Icc_self hb
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hε.1, div_le_iff₀ hε.1]
    calc _ ≤ Cw * |clampL L (φ ε b) - clampL L (φ 0 b)| := Gf_lip hw hL.le hCw hb' _ _
      _ ≤ Cw * (C * ε) := by
        apply mul_le_mul_of_nonneg_left _ hCw0
        exact le_trans (clampL_lipschitz L _ _) (hLip ε hε b hb')
      _ = Cw * C * ε := by ring
  · filter_upwards [hd] with b hb hbI
    rw [hIoc] at hbI
    obtain ⟨hder, hL', h0⟩ := hb (Ioc_subset_Icc_self hbI)
    have := (Gf_hasDerivWithinAt hw hL b hder hL' h0)
    have hset : Ici (0:ℝ) \ {0} = Ioi 0 := by
      ext x; simp only [mem_diff, mem_Ici, mem_singleton_iff, mem_Ioi]
      exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le, h.ne'⟩⟩
    rw [hasDerivWithinAt_iff_tendsto_slope, hset] at this
    refine this.congr (fun ε => ?_)
    rw [slope_def_field, sub_zero]

end ScreeningTollsDamages.PERT

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ScreeningTollsDamages.PERT
open ScreeningTollsDamages ScreeningTollsDamages.Mechanism

noncomputable def kb (bt b : ℝ) : ℝ := max (bt - b) 0

def UA (cA α ε a : ℝ) : ℝ := a - cA - ε * α

noncomputable def UB (cB bt β ε b : ℝ) : ℝ := b - cB + ε * (kb bt b - β)

def SA (cA cB bt α β ε : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < UA cA α ε q.1 ∧ UB cB bt β ε q.2 ≤ UA cA α ε q.1}

def SB (cA cB bt α β ε : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < UB cB bt β ε q.2 ∧ UA cA α ε q.1 < UB cB bt β ε q.2}

noncomputable def pchoice (cA cB bt α β ε : ℝ) (q : ℝ × ℝ) : Option Good :=
  if 0 < UA cA α ε q.1 ∧ UB cB bt β ε q.2 ≤ UA cA α ε q.1 then some Good.A
  else if 0 < UB cB bt β ε q.2 ∧ UA cA α ε q.1 < UB cB bt β ε q.2 then some Good.B
  else none

noncomputable def pmech (cA cB bt α β ε : ℝ) : Mechanism where
  toll q :=
    if 0 < UA cA α ε q.1 ∧ UB cB bt β ε q.2 ≤ UA cA α ε q.1 then cA + ε * α
    else if 0 < UB cB bt β ε q.2 ∧ UA cA α ε q.1 < UB cB bt β ε q.2 then
      (if q.2 < bt then cB + ε * β - ε * bt else cB + ε * β)
    else 0
  qual q :=
    if 0 < UA cA α ε q.1 ∧ UB cB bt β ε q.2 ≤ UA cA α ε q.1 then 1
    else if 0 < UB cB bt β ε q.2 ∧ UA cA α ε q.1 < UB cB bt β ε q.2 then
      (if q.2 < bt then 1 - ε else 1)
    else 1
  good q := pchoice cA cB bt α β ε q

variable {cA cB bt α β ε : ℝ}

lemma measurable_kb (bt : ℝ) : Measurable (kb bt) := by unfold kb; fun_prop

lemma continuous_kb (bt : ℝ) : Continuous (kb bt) := by unfold kb; fun_prop

lemma measurable_UA : Measurable (fun q : ℝ × ℝ => UA cA α ε q.1) := by unfold UA; fun_prop

lemma measurable_UB : Measurable (fun q : ℝ × ℝ => UB cB bt β ε q.2) := by
  unfold UB; exact (measurable_snd.sub_const _).add
    (measurable_const.mul (((measurable_kb bt).comp measurable_snd).sub_const _))

lemma measurableSet_SA : MeasurableSet (SA cA cB bt α β ε) :=
  (measurableSet_lt measurable_const measurable_UA).inter (measurableSet_le measurable_UB measurable_UA)

lemma measurableSet_SB : MeasurableSet (SB cA cB bt α β ε) :=
  (measurableSet_lt measurable_const measurable_UB).inter (measurableSet_lt measurable_UA measurable_UB)

lemma SA_SB_disj (q : ℝ × ℝ) (hA : q ∈ SA cA cB bt α β ε) : q ∉ SB cA cB bt α β ε := by
  intro hB; exact absurd hA.2 (not_le.2 hB.2)

lemma good_A_iff (q : ℝ × ℝ) :
    (pmech cA cB bt α β ε).good q = some Good.A ↔ q ∈ SA cA cB bt α β ε := by
  simp only [pmech, pchoice, SA, Set.mem_ofPred_eq]
  split_ifs with h1 h2 <;> simp_all

lemma good_B_iff (q : ℝ × ℝ) :
    (pmech cA cB bt α β ε).good q = some Good.B ↔ q ∈ SB cA cB bt α β ε := by
  simp only [pmech, pchoice, SB, Set.mem_ofPred_eq]
  split_ifs with h1 h2
  · constructor
    · intro h; exact absurd h (by simp)
    · intro h; exact absurd h1.2 (not_le.2 h.2)
  · simp_all
  · simp_all

lemma util_formula (p q : ℝ × ℝ) :
    (pmech cA cB bt α β ε).util p q =
      if 0 < UA cA α ε q.1 ∧ UB cB bt β ε q.2 ≤ UA cA α ε q.1 then p.1 - (cA + ε * α)
      else if 0 < UB cB bt β ε q.2 ∧ UA cA α ε q.1 < UB cB bt β ε q.2 then
        (if q.2 < bt then (1 - ε) * p.2 - (cB + ε * β - ε * bt) else p.2 - (cB + ε * β))
      else 0 := by
  simp only [Mechanism.util, pmech, pchoice]
  split_ifs <;> simp [value]

lemma util_self (q : ℝ × ℝ) :
    (pmech cA cB bt α β ε).util q q = max 0 (max (UA cA α ε q.1) (UB cB bt β ε q.2)) := by
  rw [util_formula]
  split_ifs with h1 h2 h3 h3
  · rw [max_eq_right (le_trans h1.1.le (le_max_left _ _)), max_eq_left h1.2]; unfold UA; ring
  · rw [max_eq_right (le_trans h2.1.le (le_max_right _ _)), max_eq_right h2.2.le]
    unfold UB kb; rw [max_eq_left (by linarith)]; ring
  · rw [max_eq_right (le_trans h2.1.le (le_max_right _ _)), max_eq_right h2.2.le]
    unfold UB kb; rw [max_eq_right (by linarith)]; ring
  · push Not at h1 h2
    have ha : UA cA α ε q.1 ≤ 0 := by
      by_contra hc; push Not at hc
      have := h1 hc; have := h2 (by linarith); linarith
    have hb : UB cB bt β ε q.2 ≤ 0 := by
      by_contra hc; push Not at hc
      have := h2 hc; have := h1 (by linarith); linarith
    rw [max_eq_left (max_le ha hb)]

lemma util_le (hε : 0 ≤ ε) (p q : ℝ × ℝ) :
    (pmech cA cB bt α β ε).util p q ≤ max 0 (max (UA cA α ε p.1) (UB cB bt β ε p.2)) := by
  rw [util_formula]
  have hk : bt - p.2 ≤ kb bt p.2 := le_max_left _ _
  have hk0 : 0 ≤ kb bt p.2 := le_max_right _ _
  split_ifs
  · exact le_trans (le_of_eq (by unfold UA; ring)) (le_trans (le_max_left _ _) (le_max_right _ _))
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
    unfold UB; nlinarith
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
    unfold UB; nlinarith
  · exact le_max_left _ _

lemma isIC (hε : 0 ≤ ε) (T : Set (ℝ × ℝ)) : (pmech cA cB bt α β ε).IsIC T := by
  intro p _ q _
  rw [util_self]; exact util_le hε p q

lemma isIR (T : Set (ℝ × ℝ)) : (pmech cA cB bt α β ε).IsIR T := by
  intro p _; rw [util_self]; exact le_max_left _ _

lemma wellFormed (T : Set (ℝ × ℝ)) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hA : 0 ≤ cA + ε * α)
    (hB1 : 0 ≤ cB + ε * β - ε * bt) (hB2 : 0 ≤ cB + ε * β) :
    (pmech cA cB bt α β ε).WellFormed T := by
  have hSA : MeasurableSet {q : ℝ × ℝ | 0 < UA cA α ε q.1 ∧ UB cB bt β ε q.2 ≤ UA cA α ε q.1} :=
    measurableSet_SA
  have hSB : MeasurableSet {q : ℝ × ℝ | 0 < UB cB bt β ε q.2 ∧ UA cA α ε q.1 < UB cB bt β ε q.2} :=
    measurableSet_SB
  have hbt : MeasurableSet {q : ℝ × ℝ | q.2 < bt} := measurableSet_lt measurable_snd measurable_const
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q _
    simp only [pmech]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs <;> linarith
    · split_ifs <;> linarith
    · split_ifs <;> linarith
  · exact Measurable.ite hSA measurable_const
      (Measurable.ite hSB (Measurable.ite hbt measurable_const measurable_const) measurable_const)
  · exact Measurable.ite hSA measurable_const
      (Measurable.ite hSB (Measurable.ite hbt measurable_const measurable_const) measurable_const)
  · have : {q | (pmech cA cB bt α β ε).good q = some Good.A} = SA cA cB bt α β ε := by
      ext q; exact good_A_iff q
    rw [this]; exact measurableSet_SA
  · have : {q | (pmech cA cB bt α β ε).good q = some Good.B} = SB cA cB bt α β ε := by
      ext q; exact good_B_iff q
    rw [this]; exact measurableSet_SB

lemma allocMass_A (μ : Measure (ℝ × ℝ)) (T : Set (ℝ × ℝ)) :
    allocMass μ T (pmech cA cB bt α β ε) Good.A = μ (SA cA cB bt α β ε ∩ T) := by
  unfold allocMass; congr 1; ext q; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, good_A_iff]
  exact and_comm

lemma allocMass_B (μ : Measure (ℝ × ℝ)) (T : Set (ℝ × ℝ)) :
    allocMass μ T (pmech cA cB bt α β ε) Good.B = μ (SB cA cB bt α β ε ∩ T) := by
  unfold allocMass; congr 1; ext q; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, good_B_iff]
  exact and_comm

lemma tollMech_A (μ : Measure (ℝ × ℝ)) (T : Set (ℝ × ℝ)) :
    allocMass μ T (tollMech cA cB) Good.A = μ (SA cA cB bt α β 0 ∩ T) := by
  unfold allocMass; congr 1; ext q
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, tollMech, tollChoice, SA, UA, UB, zero_mul,
    add_zero, sub_zero]
  split_ifs with h1 h2 <;> simp_all

lemma tollMech_B (μ : Measure (ℝ × ℝ)) (T : Set (ℝ × ℝ)) :
    allocMass μ T (tollMech cA cB) Good.B = μ (SB cA cB bt α β 0 ∩ T) := by
  unfold allocMass; congr 1; ext q
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, tollMech, tollChoice, SB, UA, UB, zero_mul,
    add_zero, sub_zero]
  split_ifs with h1 h2
  · constructor
    · intro h; exact absurd h.2 (by simp)
    · intro h; exact absurd h1.2 (not_le.2 h.1.2)
  · simp_all
  · simp_all

lemma paid_formula (q : ℝ × ℝ) :
    (pmech cA cB bt α β ε).paid q =
      (SA cA cB bt α β ε).indicator (fun _ => cA + ε * α) q +
      (SB cA cB bt α β ε).indicator (fun _ => cB + ε * β) q -
      (SB cA cB bt α β ε ∩ {q | q.2 < bt}).indicator (fun _ => ε * bt) q := by
  simp only [Mechanism.paid, pmech, pchoice]
  by_cases h1 : q ∈ SA cA cB bt α β ε
  · have h2 := SA_SB_disj q h1
    have h1' : 0 < UA cA α ε q.1 ∧ UB cB bt β ε q.2 ≤ UA cA α ε q.1 := h1
    rw [if_pos h1', Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
      Set.indicator_of_notMem (fun h => h2 h.1)]
    simp only [if_pos h1']; ring
  · have h1' : ¬ (0 < UA cA α ε q.1 ∧ UB cB bt β ε q.2 ≤ UA cA α ε q.1) := h1
    rw [if_neg h1', Set.indicator_of_notMem h1]
    by_cases h2 : q ∈ SB cA cB bt α β ε
    · have h2' : 0 < UB cB bt β ε q.2 ∧ UA cA α ε q.1 < UB cB bt β ε q.2 := h2
      rw [if_pos h2', Set.indicator_of_mem h2]
      simp only [if_neg h1', if_pos h2']
      by_cases h3 : q.2 < bt
      · rw [Set.indicator_of_mem (show q ∈ SB cA cB bt α β ε ∩ {q | q.2 < bt} from ⟨h2, h3⟩),
          if_pos h3]; ring
      · rw [Set.indicator_of_notMem (fun h => h3 h.2), if_neg h3]; ring
    · have h2' : ¬ (0 < UB cB bt β ε q.2 ∧ UA cA α ε q.1 < UB cB bt β ε q.2) := h2
      rw [if_neg h2', Set.indicator_of_notMem h2, Set.indicator_of_notMem (fun h => h2 h.1)]
      ring

end ScreeningTollsDamages.PERT

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ScreeningTollsDamages.PERT
open ScreeningTollsDamages ScreeningTollsDamages.Mechanism

lemma pos_iff_of_abs_lt {z e : ℝ} (h : |e| < |z|) : 0 < z + e ↔ 0 < z := by
  rcases lt_trichotomy z 0 with hz | hz | hz
  · rw [abs_of_neg hz] at h; have := abs_lt.1 h
    constructor <;> intro <;> linarith
  · rw [hz, abs_zero] at h; exact absurd h (not_lt.2 (abs_nonneg _))
  · rw [abs_of_pos hz] at h; have := abs_lt.1 h
    constructor <;> intro <;> linarith

lemma nonneg_iff_of_abs_lt {z e : ℝ} (h : |e| < |z|) : 0 ≤ z + e ↔ 0 ≤ z := by
  rcases lt_trichotomy z 0 with hz | hz | hz
  · rw [abs_of_neg hz] at h; have := abs_lt.1 h
    constructor <;> intro <;> linarith
  · rw [hz, abs_zero] at h; exact absurd h (not_lt.2 (abs_nonneg _))
  · rw [abs_of_pos hz] at h; have := abs_lt.1 h
    constructor <;> intro <;> linarith

lemma mmax_eq (u v : ℝ) :
    max 0 (max u v) = if (0 < u ∧ v ≤ u) then u else if (0 < v ∧ u < v) then v else 0 := by
  split_ifs with h1 h2
  · rw [max_eq_right (le_trans h1.1.le (le_max_left _ _)), max_eq_left h1.2]
  · rw [max_eq_right (le_trans h2.1.le (le_max_right _ _)), max_eq_right h2.2.le]
  · push Not at h1 h2
    have ha : u ≤ 0 := by
      by_contra hc; push Not at hc
      have := h1 hc; have := h2 (by linarith); linarith
    have hb : v ≤ 0 := by
      by_contra hc; push Not at hc
      have := h2 hc; have := h1 (by linarith); linarith
    rw [max_eq_left (max_le ha hb)]

lemma mmax_lip (u v u0 v0 : ℝ) :
    |max 0 (max u v) - max 0 (max u0 v0)| ≤ |u - u0| + |v - v0| := by
  have h1 := abs_max_sub_max_le_abs (max u v) (max u0 v0) 0
  rw [max_comm (max u v) 0, max_comm (max u0 v0) 0] at h1
  have h2 := abs_max_sub_max_le_max u v u0 v0
  have h3 : max |u - u0| |v - v0| ≤ |u - u0| + |v - v0| :=
    max_le (by linarith [abs_nonneg (v - v0)]) (by linarith [abs_nonneg (u - u0)])
  linarith

lemma key_event (x y x' y' e : ℝ) (hx : |e * x'| < |x|) (hy : |e * y'| < |y|)
    (hxy : |e * x' - e * y'| < |x - y|) :
    ((0 < x + e * x' ∧ y + e * y' ≤ x + e * x') ↔ (0 < x ∧ y ≤ x)) ∧
    ((0 < y + e * y' ∧ x + e * x' < y + e * y') ↔ (0 < y ∧ x < y)) ∧
    max 0 (max (x + e * x') (y + e * y')) =
      max 0 (max x y) + e * (if (0 < x ∧ y ≤ x) then x' else if (0 < y ∧ x < y) then y' else 0) := by
  have hA1 := pos_iff_of_abs_lt hx
  have hB1 := pos_iff_of_abs_lt hy
  have hA2 : y + e * y' ≤ x + e * x' ↔ y ≤ x := by
    have := nonneg_iff_of_abs_lt hxy
    constructor
    · intro h; have := this.1 (by linarith); linarith
    · intro h; have := this.2 (by linarith); linarith
  have hB2 : x + e * x' < y + e * y' ↔ x < y := by
    have h' : |e * y' - e * x'| < |y - x| := by rwa [abs_sub_comm, abs_sub_comm y]
    have := pos_iff_of_abs_lt h'
    constructor
    · intro h; have := this.1 (by linarith); linarith
    · intro h; have := this.2 (by linarith); linarith
  have hA : (0 < x + e * x' ∧ y + e * y' ≤ x + e * x') ↔ (0 < x ∧ y ≤ x) := and_congr hA1 hA2
  have hB : (0 < y + e * y' ∧ x + e * x' < y + e * y') ↔ (0 < y ∧ x < y) := and_congr hB1 hB2
  refine ⟨hA, hB, ?_⟩
  rw [mmax_eq, mmax_eq]
  by_cases h1 : 0 < x ∧ y ≤ x
  · rw [if_pos (hA.2 h1), if_pos h1, if_pos h1]
  · rw [if_neg (fun h => h1 (hA.1 h)), if_neg h1, if_neg h1]
    by_cases h2 : 0 < y ∧ x < y
    · rw [if_pos (hB.2 h2), if_pos h2, if_pos h2]
    · rw [if_neg (fun h => h2 (hB.1 h)), if_neg h2, if_neg h2]; ring

def Ntie (cA cB : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 = cA} ∪ {q | q.2 = cB} ∪ {q | q.1 - cA = q.2 - cB}

lemma null_Ntie (cA cB : ℝ) : (volume : Measure (ℝ × ℝ)) (Ntie cA cB) = 0 :=
  measure_union_null (measure_union_null (null_vline cA) (null_hline cB)) (null_diag cA cB)

variable {cA cB bt α β : ℝ}

noncomputable def Dfun (cA cB bt α β : ℝ) (q : ℝ × ℝ) : ℝ :=
  if (0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA) then -α
  else if (0 < q.2 - cB ∧ q.1 - cA < q.2 - cB) then kb bt q.2 - β else 0

noncomputable def Ufun (cA cB bt α β ε : ℝ) (q : ℝ × ℝ) : ℝ :=
  max 0 (max (UA cA α ε q.1) (UB cB bt β ε q.2))

lemma continuous_Ufun (cA cB bt α β ε : ℝ) : Continuous (Ufun cA cB bt α β ε) := by
  unfold Ufun UA UB
  have := continuous_kb bt
  fun_prop

lemma UA_eq (ε a : ℝ) : UA cA α ε a = (a - cA) + ε * (-α) := by unfold UA; ring
lemma UB_eq (ε b : ℝ) : UB cB bt β ε b = (b - cB) + ε * (kb bt b - β) := rfl

lemma event (q : ℝ × ℝ) (hq : q ∉ Ntie cA cB) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), (q ∈ SA cA cB bt α β ε ↔ q ∈ SA cA cB bt α β 0) ∧
      (q ∈ SB cA cB bt α β ε ↔ q ∈ SB cA cB bt α β 0) ∧
      Ufun cA cB bt α β ε q = Ufun cA cB bt α β 0 q + ε * Dfun cA cB bt α β q := by
  simp only [Ntie, Set.mem_union, Set.mem_ofPred_eq, not_or] at hq
  obtain ⟨⟨h1, h2⟩, h3⟩ := hq
  set x := q.1 - cA
  set y := q.2 - cB
  set x' := -α
  set y' := kb bt q.2 - β
  have hx : 0 < |x| := abs_pos.2 (sub_ne_zero.2 h1)
  have hy : 0 < |y| := abs_pos.2 (sub_ne_zero.2 h2)
  have hxy : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 h3)
  set K := |x'| + |y'| + 1
  have hK : 0 < K := by positivity
  have hm : 0 < min |x| (min |y| |x - y|) := lt_min hx (lt_min hy hxy)
  have ht : Tendsto (fun ε : ℝ => ε * K) (𝓝[>] 0) (𝓝 0) := by
    have := ((continuous_mul_const K).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  filter_upwards [ht.eventually (gt_mem_nhds hm), self_mem_nhdsWithin] with ε hε hεpos
  simp only [Set.mem_Ioi] at hεpos
  have hb1 : |ε * x'| < |x| := by
    rw [abs_mul, abs_of_pos hεpos]
    calc ε * |x'| ≤ ε * K := by apply mul_le_mul_of_nonneg_left _ hεpos.le; simp only [K]; linarith [abs_nonneg y']
      _ < _ := lt_of_lt_of_le hε (min_le_left _ _)
  have hb2 : |ε * y'| < |y| := by
    rw [abs_mul, abs_of_pos hεpos]
    calc ε * |y'| ≤ ε * K := by apply mul_le_mul_of_nonneg_left _ hεpos.le; simp only [K]; linarith [abs_nonneg x']
      _ < _ := lt_of_lt_of_le hε (le_trans (min_le_right _ _) (min_le_left _ _))
  have hb3 : |ε * x' - ε * y'| < |x - y| := by
    calc |ε * x' - ε * y'| ≤ |ε * x'| + |ε * y'| := abs_sub _ _
      _ = ε * (|x'| + |y'|) := by rw [abs_mul, abs_mul, abs_of_pos hεpos]; ring
      _ ≤ ε * K := by apply mul_le_mul_of_nonneg_left _ hεpos.le; simp only [K]; linarith
      _ < _ := lt_of_lt_of_le hε (le_trans (min_le_right _ _) (min_le_right _ _))
  obtain ⟨kA, kB, kU⟩ := key_event x y x' y' ε hb1 hb2 hb3
  have eA : q ∈ SA cA cB bt α β ε ↔ (0 < x + ε * x' ∧ y + ε * y' ≤ x + ε * x') := by
    simp only [SA, Set.mem_ofPred_eq, UA_eq, UB_eq]; rfl
  have eA0 : q ∈ SA cA cB bt α β 0 ↔ (0 < x ∧ y ≤ x) := by
    simp only [SA, Set.mem_ofPred_eq, UA_eq, UB_eq, zero_mul, add_zero]; rfl
  have eB : q ∈ SB cA cB bt α β ε ↔ (0 < y + ε * y' ∧ x + ε * x' < y + ε * y') := by
    simp only [SB, Set.mem_ofPred_eq, UA_eq, UB_eq]; rfl
  have eB0 : q ∈ SB cA cB bt α β 0 ↔ (0 < y ∧ x < y) := by
    simp only [SB, Set.mem_ofPred_eq, UA_eq, UB_eq, zero_mul, add_zero]; rfl
  refine ⟨by rw [eA, eA0]; exact kA, by rw [eB, eB0]; exact kB, ?_⟩
  simp only [Ufun, UA_eq, UB_eq, zero_mul, add_zero, Dfun]
  exact kU

lemma ae_event :
    ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (q ∈ SA cA cB bt α β ε ↔ q ∈ SA cA cB bt α β 0) ∧
      (q ∈ SB cA cB bt α β ε ↔ q ∈ SB cA cB bt α β 0) ∧
      Ufun cA cB bt α β ε q = Ufun cA cB bt α β 0 q + ε * Dfun cA cB bt α β q := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (null_Ntie cA cB)] with q hq
  exact event q hq

end ScreeningTollsDamages.PERT

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ScreeningTollsDamages.PERT
open ScreeningTollsDamages ScreeningTollsDamages.Mechanism

lemma bound_on_T {L : ℝ} {w : ℝ × ℝ → ℝ} (hw : ContinuousOn w (typeSquare L)) :
    ∃ Cw, 0 ≤ Cw ∧ ∀ q ∈ typeSquare L, |w q| ≤ Cw := by
  obtain ⟨C, hC⟩ := (isCompact_typeSquare L).exists_bound_of_continuousOn hw
  exact ⟨max C 0, le_max_right _ _, fun q hq => le_trans (by simpa using hC q hq) (le_max_left _ _)⟩

theorem util_deriv {L : ℝ} (hL : 0 ≤ L) {w : ℝ × ℝ → ℝ} (hw : ContinuousOn w (typeSquare L))
    (cA cB bt α β : ℝ) :
    Tendsto (fun ε => ((∫ q in typeSquare L, w q * Ufun cA cB bt α β ε q) -
        ∫ q in typeSquare L, w q * Ufun cA cB bt α β 0 q) / ε) (𝓝[>] 0)
      (𝓝 (∫ q in typeSquare L, w q * Dfun cA cB bt α β q)) := by
  obtain ⟨Cw, hCw0, hCw⟩ := bound_on_T hw
  set K := |α| + |bt| + L + |β|
  have hint : ∀ ε, IntegrableOn (fun q => w q * Ufun cA cB bt α β ε q) (typeSquare L) := fun ε =>
    (hw.mul (continuous_Ufun cA cB bt α β ε).continuousOn).integrableOn_compact
      (isCompact_typeSquare L)
  have heq : (fun ε => ((∫ q in typeSquare L, w q * Ufun cA cB bt α β ε q) -
        ∫ q in typeSquare L, w q * Ufun cA cB bt α β 0 q) / ε) =
      fun ε => ∫ q in typeSquare L,
        w q * ((Ufun cA cB bt α β ε q - Ufun cA cB bt α β 0 q) / ε) := by
    funext ε
    rw [← integral_sub (hint ε) (hint 0), ← integral_div]
    congr 1; funext q; ring
  rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => Cw * K) ?_ ?_
    (integrableOn_const (volume_typeSquare_lt_top L).ne) ?_
  · refine Eventually.of_forall (fun ε => ?_)
    exact (hw.mul ((((continuous_Ufun cA cB bt α β ε).sub
      (continuous_Ufun cA cB bt α β 0)).div_const ε).continuousOn)).aestronglyMeasurable
      (measurableSet_typeSquare L)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Set.mem_Ioi] at hε
    filter_upwards [ae_restrict_mem (measurableSet_typeSquare L)] with q hq
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hε]
    have hU : |Ufun cA cB bt α β ε q - Ufun cA cB bt α β 0 q| ≤ ε * K := by
      unfold Ufun
      refine le_trans (mmax_lip _ _ _ _) ?_
      have hb : |q.2| ≤ L := abs_le.2 ⟨by linarith [hq.2.1], hq.2.2⟩
      have hk : |kb bt q.2| ≤ |bt| + L := by
        unfold kb
        rw [abs_of_nonneg (le_max_right _ _)]
        refine max_le ?_ (by positivity)
        linarith [le_abs_self bt, neg_abs_le q.2]
      have e1 : UA cA α ε q.1 - UA cA α 0 q.1 = ε * (-α) := by unfold UA; ring
      have e2 : UB cB bt β ε q.2 - UB cB bt β 0 q.2 = ε * (kb bt q.2 - β) := by unfold UB; ring
      rw [e1, e2, abs_mul, abs_mul, abs_of_pos hε, abs_neg]
      have : |kb bt q.2 - β| ≤ |bt| + L + |β| := le_trans (abs_sub _ _) (by linarith)
      simp only [K]; nlinarith
    calc |w q| * (|Ufun cA cB bt α β ε q - Ufun cA cB bt α β 0 q| / ε)
        ≤ Cw * (ε * K / ε) := by
          apply mul_le_mul (hCw q hq) (div_le_div_of_nonneg_right hU hε.le)
            (div_nonneg (abs_nonneg _) hε.le) hCw0
      _ = Cw * K := by field_simp
  · filter_upwards [ae_restrict_of_ae ae_event] with q hq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hq, self_mem_nhdsWithin] with ε hε hεpos
    simp only [Set.mem_Ioi] at hεpos
    rw [hε.2.2]; field_simp; ring

theorem setInt_tendsto {L : ℝ} {w : ℝ × ℝ → ℝ} (hw : ContinuousOn w (typeSquare L))
    (S : ℝ → Set (ℝ × ℝ)) (hS : ∀ ε, MeasurableSet (S ε))
    (hev : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)), ∀ᶠ ε in 𝓝[>] (0:ℝ), (q ∈ S ε ↔ q ∈ S 0)) :
    Tendsto (fun ε => ∫ q in S ε ∩ typeSquare L, w q) (𝓝[>] 0)
      (𝓝 (∫ q in S 0 ∩ typeSquare L, w q)) := by
  obtain ⟨Cw, hCw0, hCw⟩ := bound_on_T hw
  have heq : ∀ ε, ∫ q in S ε ∩ typeSquare L, w q = ∫ q in typeSquare L, (S ε).indicator w q := by
    intro ε; rw [setIntegral_indicator (hS ε), inter_comm]
  simp_rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => Cw) ?_ ?_
    (integrableOn_const (volume_typeSquare_lt_top L).ne) ?_
  · exact Eventually.of_forall (fun ε =>
      ((hw.aestronglyMeasurable (measurableSet_typeSquare L)).indicator (hS ε)))
  · refine Eventually.of_forall (fun ε => ?_)
    filter_upwards [ae_restrict_mem (measurableSet_typeSquare L)] with q hq
    rw [Real.norm_eq_abs]
    by_cases h : q ∈ S ε
    · rw [Set.indicator_of_mem h]; exact hCw q hq
    · rw [Set.indicator_of_notMem h, abs_zero]; exact hCw0
  · filter_upwards [ae_restrict_of_ae hev] with q hq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hq] with ε hε
    by_cases h : q ∈ S 0
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hε.2 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hε.1 h'))]

end ScreeningTollsDamages.PERT

open MeasureTheory Set Filter Topology
open scoped ENNReal Interval

namespace ScreeningTollsDamages.PERT
open ScreeningTollsDamages ScreeningTollsDamages.Mechanism

noncomputable def gx (L : ℝ) (g : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ := g (clampL L a) (clampL L b)

lemma continuous_gx {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L)) :
    Continuous (fun p : ℝ × ℝ => gx L g p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × ℝ => (clampL L p.1, clampL L p.2)) :=
    ((continuous_clampL L).comp continuous_fst).prodMk ((continuous_clampL L).comp continuous_snd)
  exact hg.comp_continuous hc (fun p =>
    ⟨⟨clampL_nonneg L _, clampL_le hL _⟩, ⟨clampL_nonneg L _, clampL_le hL _⟩⟩)

lemma gx_eq {L : ℝ} {g : ℝ → ℝ → ℝ} {a b : ℝ} (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    gx L g a b = g a b := by
  unfold gx; rw [clampL_of_mem ha.1 ha.2, clampL_of_mem hb.1 hb.2]

lemma integral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioo a b, f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton b)] with x hx hxI
  rw [uIoc_of_le hab] at hxI
  exact h x ⟨hxI.1, lt_of_le_of_ne hxI.2 (fun h => hx (by rw [h]; rfl))⟩

theorem mass_eq_Gf {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (φ : ℝ → ℝ)
    (hsand : ∀ a b, a ∈ Icc 0 L → b ∈ Icc 0 L →
      (φ b < a → (a, b) ∈ E) ∧ ((a, b) ∈ E → φ b ≤ a)) :
    ∫ q in E ∩ typeSquare L, g q.1 q.2 = ∫ b in (0:ℝ)..L, Gf (gx L g) L (φ b) b := by
  have h1 : ∫ q in E ∩ typeSquare L, g q.1 q.2 = ∫ q in E ∩ typeSquare L, gx L g q.1 q.2 :=
    setIntegral_congr_fun (hE.inter (measurableSet_typeSquare L))
      (fun q hq => (gx_eq hq.2.1 hq.2.2).symm)
  rw [h1, slice_rep hL ((continuous_gx hL hg).continuousOn.integrableOn_compact
    (isCompact_typeSquare L)) hE φ (fun _ => L + 1) ?_]
  · rw [intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc (fun b _ => ?_)
    have hcl : clampL L (L + 1) = L := by unfold clampL; rw [min_eq_left (by linarith), max_eq_right hL]
    simp only [hcl, Gf]
    rw [intervalIntegral.integral_of_le (clampL_le hL _)]
  · intro a b ha hb
    obtain ⟨h1, h2⟩ := hsand a b ha hb
    exact ⟨fun h => h1 h.1, fun h => ⟨h2 h, by linarith [ha.2]⟩⟩

noncomputable def phiA (cA cB bt α β ε b : ℝ) : ℝ := cA + ε * α + max 0 (UB cB bt β ε b)

noncomputable def dA (cB bt α β b : ℝ) : ℝ := α + if cB < b then kb bt b - β else 0

variable {cA cB bt α β : ℝ}

lemma sand_A (ε a b : ℝ) :
    (phiA cA cB bt α β ε b < a → (a, b) ∈ SA cA cB bt α β ε) ∧
      ((a, b) ∈ SA cA cB bt α β ε → phiA cA cB bt α β ε b ≤ a) := by
  unfold phiA SA UA
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := le_max_left 0 (UB cB bt β ε b); simp only; linarith
    · have := le_max_right 0 (UB cB bt β ε b); simp only; linarith
  · rintro ⟨h1, h2⟩
    simp only at h1 h2
    have := max_le h1.le h2
    linarith

lemma continuous_phiA (ε : ℝ) : Continuous (phiA cA cB bt α β ε) := by
  unfold phiA UB; have := continuous_kb bt; fun_prop

lemma phiA_lip {L : ℝ} {ε b : ℝ} (hε : 0 < ε) (hb : b ∈ Icc 0 L) :
    |phiA cA cB bt α β ε b - phiA cA cB bt α β 0 b| ≤ (|α| + |bt| + L + |β|) * ε := by
  unfold phiA
  have h1 := abs_max_sub_max_le_abs (UB cB bt β ε b) (UB cB bt β 0 b) 0
  rw [max_comm _ 0, max_comm _ 0] at h1
  have e2 : UB cB bt β ε b - UB cB bt β 0 b = ε * (kb bt b - β) := by unfold UB; ring
  rw [e2, abs_mul, abs_of_pos hε] at h1
  have hk : |kb bt b| ≤ |bt| + L := by
    unfold kb
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by linarith [abs_nonneg bt, hb.1, hb.2])
    linarith [le_abs_self bt, hb.1, hb.2]
  have hkb : |kb bt b - β| ≤ |bt| + L + |β| := le_trans (abs_sub _ _) (by linarith)
  have : cA + ε * α + max 0 (UB cB bt β ε b) - (cA + 0 * α + max 0 (UB cB bt β 0 b)) =
      ε * α + (max 0 (UB cB bt β ε b) - max 0 (UB cB bt β 0 b)) := by ring
  rw [this]
  calc _ ≤ |ε * α| + |max 0 (UB cB bt β ε b) - max 0 (UB cB bt β 0 b)| := abs_add_le _ _
    _ ≤ ε * |α| + ε * (|bt| + L + |β|) := by
        rw [abs_mul, abs_of_pos hε]
        have := mul_le_mul_of_nonneg_left hkb hε.le
        linarith
    _ = _ := by ring

lemma phiA_deriv {b : ℝ} (hb : b ≠ cB) :
    HasDerivWithinAt (fun ε => phiA cA cB bt α β ε b) (dA cB bt α β b) (Ici 0) 0 := by
  have hUB : Tendsto (fun ε => UB cB bt β ε b) (𝓝 0) (𝓝 (b - cB)) := by
    have : Continuous (fun ε => UB cB bt β ε b) := by unfold UB; fun_prop
    have h := this.tendsto 0
    simp only [UB, zero_mul, add_zero] at h
    exact h
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · have hev : (fun ε => phiA cA cB bt α β ε b) =ᶠ[𝓝 0] fun ε => cA + ε * α := by
      filter_upwards [hUB (Iio_mem_nhds (by linarith : b - cB < 0))] with ε hε
      have hε' : UB cB bt β ε b < 0 := hε
      unfold phiA; rw [max_eq_left hε'.le, add_zero]
    have hd : HasDerivAt (fun ε : ℝ => cA + ε * α) (dA cB bt α β b) 0 := by
      unfold dA; rw [if_neg (not_lt.2 hlt.le), add_zero]
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const α).const_add cA
    exact (hd.congr_of_eventuallyEq hev).hasDerivWithinAt
  · have hev : (fun ε => phiA cA cB bt α β ε b) =ᶠ[𝓝 0]
        fun ε => cA + ε * α + (b - cB + ε * (kb bt b - β)) := by
      filter_upwards [hUB (Ioi_mem_nhds (by linarith : 0 < b - cB))] with ε hε
      have hε' : 0 < UB cB bt β ε b := hε
      unfold phiA; rw [max_eq_right hε'.le]; rfl
    have hd : HasDerivAt (fun ε : ℝ => cA + ε * α + (b - cB + ε * (kb bt b - β)))
        (dA cB bt α β b) 0 := by
      unfold dA; rw [if_pos hgt]
      have hf : (fun ε : ℝ => cA + ε * α + (b - cB + ε * (kb bt b - β))) =
          fun ε => (cA + (b - cB)) + ε * (α + (kb bt b - β)) := by funext ε; ring
      rw [hf]
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (α + (kb bt b - β))).const_add (cA + (b - cB))
    exact (hd.congr_of_eventuallyEq hev).hasDerivWithinAt

theorem massA_deriv_raw {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hcA : 0 ≤ cA) (hcAL : cA < L) (hα : cA = 0 → 0 ≤ α) :
    Tendsto (fun ε => ((∫ q in SA cA cB bt α β ε ∩ typeSquare L, g q.1 q.2) -
        ∫ q in SA cA cB bt α β 0 ∩ typeSquare L, g q.1 q.2) / ε) (𝓝[>] 0)
      (𝓝 (∫ b in (0:ℝ)..L, if phiA cA cB bt α β 0 b ∈ Ico 0 L then
        -(gx L g (phiA cA cB bt α β 0 b) b * dA cB bt α β b) else 0)) := by
  have hrep : ∀ ε, ∫ q in SA cA cB bt α β ε ∩ typeSquare L, g q.1 q.2 =
      ∫ b in (0:ℝ)..L, Gf (gx L g) L (phiA cA cB bt α β ε b) b := fun ε =>
    mass_eq_Gf hL.le hg measurableSet_SA _ (fun a b _ _ => sand_A ε a b)
  simp_rw [hrep]
  refine slice_deriv hL (continuous_gx hL.le hg) (fun ε b => phiA cA cB bt α β ε b)
    (dA cB bt α β) (fun ε => (continuous_phiA ε).measurable) one_pos
    (fun ε hε b hb => phiA_lip hε.1 hb) ?_
  have hnull : (volume : Measure ℝ) {cB, L - cA + cB} = 0 :=
    (Set.toFinite _).measure_zero _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with b hb _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb
  obtain ⟨hb1, hb2⟩ := hb
  have h0 : phiA cA cB bt α β 0 b = cA + max 0 (b - cB) := by
    unfold phiA UB; ring_nf
  refine ⟨phiA_deriv hb1, ?_, ?_⟩
  · rw [h0]
    rcases lt_or_gt_of_ne hb1 with hlt | hgt
    · rw [max_eq_left (by linarith)]; linarith
    · rw [max_eq_right (by linarith)]; intro h; apply hb2; linarith
  · rw [h0]; intro h
    have hm := le_max_left 0 (b - cB)
    have hcA0 : cA = 0 := by linarith
    have hm0 : max 0 (b - cB) = 0 := by linarith
    have hlt : b < cB := by
      rcases lt_or_gt_of_ne hb1 with hlt | hgt
      · exact hlt
      · have := le_max_right 0 (b - cB); linarith
    unfold dA; rw [if_neg (not_lt.2 hlt.le), add_zero]; exact hα hcA0

lemma piece {F G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hG : Continuous G)
    (h : ∀ x ∈ Ioo a b, F x = G x) :
    IntervalIntegrable F volume a b ∧ ∫ x in a..b, F x = ∫ x in a..b, G x := by
  refine ⟨(hG.intervalIntegrable a b).congr_uIoo (fun x hx => ?_), integral_congr_Ioo hab h⟩
  rw [uIoo_of_le hab] at hx
  exact (h x hx).symm

theorem massA_value {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hcA : 0 ≤ cA) (hcAL : cA < L) (hcB : 0 < cB) (hcBL : cB < L) :
    (∫ b in (0:ℝ)..L, if phiA cA cB bt α β 0 b ∈ Ico 0 L then
        -(gx L g (phiA cA cB bt α β 0 b) b * dA cB bt α β b) else 0) =
      -α * (∫ b in (0:ℝ)..cB, g cA b) -
        ∫ b in cB..(min L (L + cB - cA)), g (b - cB + cA) b * (α + (kb bt b - β)) := by
  have hgc := continuous_gx hL.le hg
  have hk := continuous_kb bt
  set m := min L (L + cB - cA) with hm
  have hm1 : cB ≤ m := le_min hcBL.le (by linarith)
  have hm2 : m ≤ L := min_le_left _ _
  have h0 : ∀ b, phiA cA cB bt α β 0 b = cA + max 0 (b - cB) := by
    intro b; unfold phiA UB; ring_nf
  set F := fun b => if phiA cA cB bt α β 0 b ∈ Ico 0 L then
        -(gx L g (phiA cA cB bt α β 0 b) b * dA cB bt α β b) else 0
  obtain ⟨I0, E0⟩ := piece (F := F) (G := fun b => -(gx L g cA b * α)) hcB.le
    (by fun_prop) (by
      intro b hb
      simp only [F, h0, max_eq_left (by linarith [hb.2] : b - cB ≤ 0), add_zero]
      rw [if_pos ⟨hcA, hcAL⟩]
      unfold dA; rw [if_neg (not_lt.2 hb.2.le), add_zero])
  obtain ⟨I1, E1⟩ := piece (F := F)
    (G := fun b => -(gx L g (b - cB + cA) b * (α + (kb bt b - β)))) hm1
    (by fun_prop) (by
      intro b hb
      have hbm : b < L + cB - cA := lt_of_lt_of_le hb.2 (min_le_right _ _)
      simp only [F, h0, max_eq_right (by linarith [hb.1] : 0 ≤ b - cB)]
      rw [if_pos ⟨by linarith [hb.1], by linarith⟩]
      unfold dA; rw [if_pos hb.1]; ring_nf)
  obtain ⟨I2, E2⟩ := piece (F := F) (G := fun _ => 0) hm2 (by fun_prop) (by
      intro b hb
      have hmL : m < L := lt_trans hb.1 hb.2
      have hmeq : m = L + cB - cA := by
        rcases min_choice L (L + cB - cA) with h | h
        · rw [← hm] at h; linarith
        · rw [← hm] at h; exact h
      have hcBb : cB < b := lt_of_le_of_lt hm1 hb.1
      simp only [F, h0, max_eq_right (by linarith : 0 ≤ b - cB)]
      rw [if_neg (fun h => by linarith [h.2, hb.1])])
  have hsplit : ∫ b in (0:ℝ)..L, F b = (∫ b in (0:ℝ)..cB, F b) + (∫ b in cB..m, F b) +
      ∫ b in m..L, F b := by
    rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals I1 I2,
      intervalIntegral.integral_add_adjacent_intervals I0 (I1.trans I2)]
  show ∫ b in (0:ℝ)..L, F b = _
  rw [hsplit, E0, E1, E2, intervalIntegral.integral_zero, add_zero]
  have c0 : ∫ b in (0:ℝ)..cB, -(gx L g cA b * α) = -α * ∫ b in (0:ℝ)..cB, g cA b := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_congr (g := fun b => g cA b) (fun b hb => by
      rw [uIcc_of_le hcB.le] at hb
      exact gx_eq ⟨hcA, hcAL.le⟩ ⟨hb.1, by linarith [hb.2]⟩)]
    ring
  have c1 : ∫ b in cB..m, -(gx L g (b - cB + cA) b * (α + (kb bt b - β))) =
      -∫ b in cB..m, g (b - cB + cA) b * (α + (kb bt b - β)) := by
    rw [intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr (fun b hb => ?_)
    rw [uIcc_of_le hm1] at hb
    have hbm : b ≤ L + cB - cA := le_trans hb.2 (min_le_right _ _)
    rw [gx_eq ⟨by linarith [hb.1], by linarith⟩ ⟨by linarith [hb.1], le_trans hb.2 hm2⟩]
  rw [c0, c1]; ring

theorem massA_deriv {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hcA : 0 ≤ cA) (hcAL : cA < L) (hcB : 0 < cB) (hcBL : cB < L) (hα : cA = 0 → 0 ≤ α) :
    Tendsto (fun ε => ((∫ q in SA cA cB bt α β ε ∩ typeSquare L, g q.1 q.2) -
        ∫ q in SA cA cB bt α β 0 ∩ typeSquare L, g q.1 q.2) / ε) (𝓝[>] 0)
      (𝓝 (-α * (∫ b in (0:ℝ)..cB, g cA b) -
        ∫ b in cB..(min L (L + cB - cA)), g (b - cB + cA) b * (α + (kb bt b - β)))) := by
  rw [← massA_value hL hg hcA hcAL hcB hcBL]
  exact massA_deriv_raw hL hg hcA hcAL hα

end ScreeningTollsDamages.PERT

open MeasureTheory Set Filter Topology
open scoped ENNReal Interval

namespace ScreeningTollsDamages.PERT
open ScreeningTollsDamages ScreeningTollsDamages.Mechanism

theorem slice_rep2 {L : ℝ} (hL : 0 ≤ L) {w : ℝ × ℝ → ℝ} (hw : IntegrableOn w (typeSquare L))
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (lo hi : ℝ → ℝ)
    (hsand : ∀ a b, a ∈ Icc 0 L → b ∈ Icc 0 L →
      ((lo a < b ∧ b < hi a) → (a, b) ∈ E) ∧ ((a, b) ∈ E → lo a ≤ b ∧ b ≤ hi a)) :
    ∫ q in E ∩ typeSquare L, w q =
      ∫ a in Icc 0 L, ∫ b in Ioc (clampL L (lo a)) (clampL L (hi a)), w (a, b) := by
  rw [inter_comm, ← setIntegral_indicator hE, restrict_typeSquare]
  have hint : Integrable (E.indicator w)
      (((volume : Measure ℝ).restrict (Icc 0 L)).prod ((volume : Measure ℝ).restrict (Icc 0 L))) := by
    rw [← restrict_typeSquare]; exact hw.indicator hE
  rw [integral_prod _ hint]
  refine setIntegral_congr_fun measurableSet_Icc (fun a ha => ?_)
  have hslice : (fun b => E.indicator w (a, b)) =
      ((fun b => (a, b)) ⁻¹' E).indicator (fun b => w (a, b)) := by
    ext b; rfl
  rw [hslice, setIntegral_indicator (measurable_prodMk_left hE)]
  apply setIntegral_congr_set
  have hfin : ({0, L, lo a, hi a} : Set ℝ).Finite := by
    simp only [Set.finite_insert, Set.finite_singleton]
  have hnull : volume ({0, L, lo a, hi a} : Set ℝ) = 0 := hfin.measure_zero _
  rw [eventuallyEq_set]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb
  obtain ⟨hb0, hbL, hblo, hbhi⟩ := hb
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, Set.mem_Ioc]
  unfold clampL
  constructor
  · rintro ⟨⟨h0, h1⟩, hE'⟩
    obtain ⟨_, h2⟩ := hsand a b ha ⟨h0, h1⟩
    obtain ⟨h3, h4⟩ := h2 hE'
    have h3' : lo a < b := lt_of_le_of_ne h3 (Ne.symm hblo)
    have h4' : b < hi a := lt_of_le_of_ne h4 hbhi
    have h0' : 0 < b := lt_of_le_of_ne h0 (Ne.symm hb0)
    refine ⟨max_lt h0' (lt_of_le_of_lt (min_le_right _ _) h3'), ?_⟩
    exact le_max_of_le_right (le_min h1 h4'.le)
  · rintro ⟨h1, h2⟩
    have h0' : 0 < b := lt_of_le_of_lt (le_max_left _ _) h1
    have h2' : b ≤ min L (hi a) := by
      rcases le_max_iff.1 h2 with h | h
      · exact absurd h (not_le.2 h0')
      · exact h
    have hbL' : b ≤ L := le_trans h2' (min_le_left _ _)
    have hbhi' : b < hi a := lt_of_le_of_ne (le_trans h2' (min_le_right _ _)) hbhi
    have hlo' : lo a < b := by
      have := lt_of_le_of_lt (le_max_right _ _) h1
      rcases min_lt_iff.1 this with h | h
      · exact absurd h (not_lt.2 hbL')
      · exact h
    exact ⟨⟨h0'.le, hbL'⟩, (hsand a b ha ⟨h0'.le, hbL'⟩).1 ⟨hlo', hbhi'⟩⟩

theorem mass_eq_Gf2 {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (χ : ℝ → ℝ)
    (hsand : ∀ a b, a ∈ Icc 0 L → b ∈ Icc 0 L →
      (χ a < b → (a, b) ∈ E) ∧ ((a, b) ∈ E → χ a ≤ b)) :
    ∫ q in E ∩ typeSquare L, g q.1 q.2 =
      ∫ a in (0:ℝ)..L, Gf (fun x y => gx L g y x) L (χ a) a := by
  have h1 : ∫ q in E ∩ typeSquare L, g q.1 q.2 = ∫ q in E ∩ typeSquare L, gx L g q.1 q.2 :=
    setIntegral_congr_fun (hE.inter (measurableSet_typeSquare L))
      (fun q hq => (gx_eq hq.2.1 hq.2.2).symm)
  rw [h1, slice_rep2 hL ((continuous_gx hL hg).continuousOn.integrableOn_compact
    (isCompact_typeSquare L)) hE χ (fun _ => L + 1) ?_]
  · rw [intervalIntegral.integral_of_le hL, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc (fun a _ => ?_)
    have hcl : clampL L (L + 1) = L := by unfold clampL; rw [min_eq_left (by linarith), max_eq_right hL]
    simp only [hcl, Gf]
    rw [intervalIntegral.integral_of_le (clampL_le hL _)]
  · intro a b ha hb
    obtain ⟨h1, h2⟩ := hsand a b ha hb
    exact ⟨fun h => h1 h.1, fun h => ⟨h2 h, by linarith [hb.2]⟩⟩

variable {cA cB bt α β : ℝ}

noncomputable def UBinv (cB bt β ε v : ℝ) : ℝ :=
  if v + cB + ε * β < bt then (v + cB + ε * β - ε * bt) / (1 - ε) else v + cB + ε * β

noncomputable def chiB (cA cB bt α β ε a : ℝ) : ℝ := UBinv cB bt β ε (max 0 (UA cA α ε a))

noncomputable def dB (cA cB bt α β a : ℝ) : ℝ :=
  (if cA < a then -α else 0) + β - kb bt (max 0 (a - cA) + cB)

lemma kb_sub_ge (b1 b2 : ℝ) : kb bt b1 - kb bt b2 ≥ -|b1 - b2| := by
  unfold kb
  have := abs_max_sub_max_le_abs (bt - b1) (bt - b2) 0
  have h2 : |bt - b1 - (bt - b2)| = |b1 - b2| := by rw [abs_sub_comm]; congr 1; ring
  rw [h2] at this
  linarith [neg_abs_le (max (bt - b1) 0 - max (bt - b2) 0)]

lemma UB_gap {ε b1 b2 : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (h : b2 ≤ b1) :
    (1 - ε) * (b1 - b2) ≤ UB cB bt β ε b1 - UB cB bt β ε b2 := by
  unfold UB
  have hk := kb_sub_ge (bt := bt) b1 b2
  rw [abs_of_nonneg (by linarith)] at hk
  nlinarith

lemma UB_UBinv {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (v : ℝ) :
    UB cB bt β ε (UBinv cB bt β ε v) = v := by
  unfold UBinv UB kb
  have h1ε : (0:ℝ) < 1 - ε := by linarith
  split_ifs with h
  · have hlt : (v + cB + ε * β - ε * bt) / (1 - ε) < bt := by
      rw [div_lt_iff₀ h1ε]; nlinarith
    rw [max_eq_left (by linarith)]
    field_simp; ring
  · rw [max_eq_right (by linarith)]; ring

lemma sand_B {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (a b : ℝ) :
    (chiB cA cB bt α β ε a < b → (a, b) ∈ SB cA cB bt α β ε) ∧
      ((a, b) ∈ SB cA cB bt α β ε → chiB cA cB bt α β ε a ≤ b) := by
  have hinv := UB_UBinv (cB := cB) (bt := bt) (β := β) hε hε1 (max 0 (UA cA α ε a))
  constructor
  · intro h
    have := UB_gap (cB := cB) (bt := bt) (β := β) hε hε1.le h.le
    unfold chiB at h this
    rw [hinv] at this
    have hpos : 0 < (1 - ε) * (b - UBinv cB bt β ε (max 0 (UA cA α ε a))) :=
      mul_pos (by linarith) (by linarith)
    refine ⟨?_, ?_⟩
    · have := le_max_left 0 (UA cA α ε a); simp only; linarith
    · have := le_max_right 0 (UA cA α ε a); simp only; linarith
  · rintro ⟨h1, h2⟩
    by_contra hc
    push Not at hc
    have := UB_gap (cB := cB) (bt := bt) (β := β) hε hε1.le hc.le
    unfold chiB at this hc
    rw [hinv] at this
    have hm := max_lt h1 h2
    simp only at hm
    have : 0 < (1 - ε) * (UBinv cB bt β ε (max 0 (UA cA α ε a)) - b) :=
      mul_pos (by linarith) (by linarith)
    linarith

lemma measurable_chiB (ε : ℝ) : Measurable (chiB cA cB bt α β ε) := by
  unfold chiB UBinv UA
  refine Measurable.ite ?_ (by fun_prop) (by fun_prop)
  exact measurableSet_lt (by fun_prop) measurable_const

lemma chiB_zero (a : ℝ) : chiB cA cB bt α β 0 a = max 0 (a - cA) + cB := by
  unfold chiB UBinv UA
  simp only [zero_mul, add_zero, sub_zero, div_one]
  split_ifs <;> ring

lemma chiB_lip {L ε a : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 2) (hcB : 0 ≤ cB) (ha : a ∈ Icc 0 L) :
    |chiB cA cB bt α β ε a - chiB cA cB bt α β 0 a| ≤
      (2 * (|α| + |β| + |bt| + L + |cA| + |cB|)) * ε := by
  set x0 := chiB cA cB bt α β 0 a
  set xe := chiB cA cB bt α β ε a
  have h0 : x0 = max 0 (a - cA) + cB := chiB_zero a
  have hUe : UB cB bt β ε xe = max 0 (UA cA α ε a) :=
    UB_UBinv (cB := cB) (bt := bt) (β := β) hε.le (by linarith) _
  have hU0 : UB cB bt β ε x0 = max 0 (a - cA) + ε * (kb bt x0 - β) := by
    unfold UB; rw [h0]; ring
  have hv : |max 0 (UA cA α ε a) - max 0 (a - cA)| ≤ ε * |α| := by
    have := abs_max_sub_max_le_abs (UA cA α ε a) (a - cA) 0
    rw [max_comm _ 0, max_comm _ 0] at this
    have e : UA cA α ε a - (a - cA) = -(ε * α) := by unfold UA; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hε] at this; exact this
  have hk : |kb bt x0| ≤ |bt| + L + |cA| + |cB| := by
    unfold kb
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by have : 0 ≤ L := le_trans ha.1 ha.2; positivity)
    have : 0 ≤ x0 := by rw [h0]; have := le_max_left 0 (a - cA); linarith
    have : 0 ≤ L := le_trans ha.1 ha.2
    linarith [le_abs_self bt, abs_nonneg cA, abs_nonneg cB]
  have hdiff : |UB cB bt β ε xe - UB cB bt β ε x0| ≤ ε * (|α| + |β| + |bt| + L + |cA| + |cB|) := by
    rw [hUe, hU0]
    have : max 0 (UA cA α ε a) - (max 0 (a - cA) + ε * (kb bt x0 - β)) =
        (max 0 (UA cA α ε a) - max 0 (a - cA)) - ε * (kb bt x0 - β) := by ring
    rw [this]
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul, abs_of_pos hε]
    have : |kb bt x0 - β| ≤ |kb bt x0| + |β| := abs_sub _ _
    nlinarith
  have hgap : (1 - ε) * |xe - x0| ≤ |UB cB bt β ε xe - UB cB bt β ε x0| := by
    rcases le_total x0 xe with h | h
    · have := UB_gap (cB := cB) (bt := bt) (β := β) hε.le (by linarith) h
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by nlinarith)]
      exact this
    · have := UB_gap (cB := cB) (bt := bt) (β := β) hε.le (by linarith) h
      rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by nlinarith)]
      exact this
  have hK : 0 ≤ |α| + |β| + |bt| + L + |cA| + |cB| := by
    have : 0 ≤ L := le_trans ha.1 ha.2
    positivity
  have : |xe - x0| ≤ 2 * (ε * (|α| + |β| + |bt| + L + |cA| + |cB|)) := by
    have h1 : (1 - ε) * |xe - x0| ≤ ε * (|α| + |β| + |bt| + L + |cA| + |cB|) :=
      le_trans hgap hdiff
    nlinarith [abs_nonneg (xe - x0)]
  linarith

lemma UBinv_affine_deriv (v0 v' : ℝ) (hx : v0 + cB ≠ bt) :
    HasDerivAt (fun ε => UBinv cB bt β ε (v0 + ε * v')) (v' + β - kb bt (v0 + cB)) 0 := by
  have hc : Tendsto (fun ε : ℝ => v0 + ε * v' + cB + ε * β) (𝓝 0) (𝓝 (v0 + cB)) := by
    have : Continuous (fun ε : ℝ => v0 + ε * v' + cB + ε * β) := by fun_prop
    simpa using this.tendsto 0
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : (fun ε => UBinv cB bt β ε (v0 + ε * v')) =ᶠ[𝓝 0]
        fun ε => (v0 + ε * v' + cB + ε * β - ε * bt) / (1 - ε) := by
      filter_upwards [hc (Iio_mem_nhds hlt)] with ε hε
      have hε' : v0 + ε * v' + cB + ε * β < bt := hε
      unfold UBinv; rw [if_pos hε']
    have hn : HasDerivAt (fun ε : ℝ => v0 + ε * v' + cB + ε * β - ε * bt) (v' + β - bt) 0 := by
      have hf : (fun ε : ℝ => v0 + ε * v' + cB + ε * β - ε * bt) =
          fun ε => (v0 + cB) + ε * (v' + β - bt) := by funext ε; ring
      rw [hf]; simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v' + β - bt)).const_add (v0 + cB)
    have hd : HasDerivAt (fun ε : ℝ => 1 - ε) (-1) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_sub 1
    have := hn.div hd (by norm_num)
    have hval : ((v' + β - bt) * (1 - 0) - (v0 + 0 * v' + cB + 0 * β - 0 * bt) * -1) / (1 - 0) ^ 2 =
        v' + β - kb bt (v0 + cB) := by
      unfold kb; rw [max_eq_left (by linarith)]; ring
    rw [hval] at this
    exact this.congr_of_eventuallyEq hev
  · have hev : (fun ε => UBinv cB bt β ε (v0 + ε * v')) =ᶠ[𝓝 0]
        fun ε => v0 + ε * v' + cB + ε * β := by
      filter_upwards [hc (Ioi_mem_nhds hgt)] with ε hε
      have hε' : bt < v0 + ε * v' + cB + ε * β := hε
      unfold UBinv; rw [if_neg (not_lt.2 hε'.le)]
    have hn : HasDerivAt (fun ε : ℝ => v0 + ε * v' + cB + ε * β) (v' + β - kb bt (v0 + cB)) 0 := by
      have hf : (fun ε : ℝ => v0 + ε * v' + cB + ε * β) =
          fun ε => (v0 + cB) + ε * (v' + β) := by funext ε; ring
      rw [hf]
      have hk : kb bt (v0 + cB) = 0 := by unfold kb; rw [max_eq_right (by linarith)]
      rw [hk, sub_zero]
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v' + β)).const_add (v0 + cB)
    exact hn.congr_of_eventuallyEq hev

lemma chiB_deriv {a : ℝ} (ha1 : a ≠ cA) (ha2 : a ≠ bt - cB + cA) (hcB : cB < bt) :
    HasDerivWithinAt (fun ε => chiB cA cB bt α β ε a) (dB cA cB bt α β a) (Ici 0) 0 := by
  have hUA : Tendsto (fun ε => UA cA α ε a) (𝓝 0) (𝓝 (a - cA)) := by
    have : Continuous (fun ε => UA cA α ε a) := by unfold UA; fun_prop
    simpa [UA] using this.tendsto 0
  rcases lt_or_gt_of_ne ha1 with hlt | hgt
  · have hev : (fun ε => chiB cA cB bt α β ε a) =ᶠ[𝓝 0]
        fun ε => UBinv cB bt β ε (0 + ε * 0) := by
      filter_upwards [hUA (Iio_mem_nhds (by linarith : a - cA < 0))] with ε hε
      have hε' : UA cA α ε a < 0 := hε
      unfold chiB; rw [max_eq_left hε'.le]; simp
    have hd := UBinv_affine_deriv (cB := cB) (bt := bt) (β := β) 0 0 (by linarith)
    have hval : (0 : ℝ) + β - kb bt (0 + cB) = dB cA cB bt α β a := by
      unfold dB; rw [if_neg (not_lt.2 hlt.le), max_eq_left (by linarith)]
    rw [hval] at hd
    exact (hd.congr_of_eventuallyEq hev).hasDerivWithinAt
  · have hev : (fun ε => chiB cA cB bt α β ε a) =ᶠ[𝓝 0]
        fun ε => UBinv cB bt β ε ((a - cA) + ε * (-α)) := by
      filter_upwards [hUA (Ioi_mem_nhds (by linarith : 0 < a - cA))] with ε hε
      have hε' : 0 < UA cA α ε a := hε
      unfold chiB; rw [max_eq_right hε'.le]; unfold UA; ring_nf
    have hd := UBinv_affine_deriv (cB := cB) (bt := bt) (β := β) (a - cA) (-α)
      (fun h => ha2 (by linarith))
    have hval : -α + β - kb bt (a - cA + cB) = dB cA cB bt α β a := by
      unfold dB; rw [if_pos hgt, max_eq_right (by linarith)]
    rw [hval] at hd
    exact (hd.congr_of_eventuallyEq hev).hasDerivWithinAt

theorem massB_deriv_raw {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hcB : 0 < cB) (hcBL : cB < L) (hbt : cB < bt) :
    Tendsto (fun ε => ((∫ q in SB cA cB bt α β ε ∩ typeSquare L, g q.1 q.2) -
        ∫ q in SB cA cB bt α β 0 ∩ typeSquare L, g q.1 q.2) / ε) (𝓝[>] 0)
      (𝓝 (∫ a in (0:ℝ)..L, if chiB cA cB bt α β 0 a ∈ Ico 0 L then
        -(gx L g a (chiB cA cB bt α β 0 a) * dB cA cB bt α β a) else 0)) := by
  have hrep : ∀ ε, 0 ≤ ε → ε < 1 → ∫ q in SB cA cB bt α β ε ∩ typeSquare L, g q.1 q.2 =
      ∫ a in (0:ℝ)..L, Gf (fun x y => gx L g y x) L (chiB cA cB bt α β ε a) a := fun ε h0 h1 =>
    mass_eq_Gf2 hL.le hg measurableSet_SB _ (fun a b _ _ => sand_B h0 h1 a b)
  have hw : Continuous (fun p : ℝ × ℝ => (fun x y => gx L g y x) p.1 p.2) :=
    (continuous_gx hL.le hg).comp continuous_swap
  have hlim := slice_deriv (w := fun x y => gx L g y x) hL hw (fun ε a => chiB cA cB bt α β ε a)
    (dB cA cB bt α β) (fun ε => measurable_chiB ε) (by norm_num : (0:ℝ) < 1 / 2)
    (fun ε hε a ha => chiB_lip hε.1 hε.2 hcB.le ha) ?_
  · refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with ε hε
    rw [hrep ε hε.1.le hε.2, hrep 0 le_rfl one_pos]
  · have hnull : (volume : Measure ℝ) {cA, bt - cB + cA, L + cA - cB} = 0 :=
      (Set.toFinite _).measure_zero _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with a ha _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
    obtain ⟨ha1, ha2, ha3⟩ := ha
    refine ⟨chiB_deriv ha1 ha2 hbt, ?_, ?_⟩
    · rw [chiB_zero]
      rcases lt_or_gt_of_ne ha1 with hlt | hgt
      · rw [max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (by linarith)]; intro h; apply ha3; linarith
    · rw [chiB_zero]; intro h
      have := le_max_left 0 (a - cA); linarith

theorem massB_value {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hcA : 0 ≤ cA) (hcAL : cA < L) (hcB : 0 < cB) (hcBL : cB < L) :
    (∫ a in (0:ℝ)..L, if chiB cA cB bt α β 0 a ∈ Ico 0 L then
        -(gx L g a (chiB cA cB bt α β 0 a) * dB cA cB bt α β a) else 0) =
      -(β - kb bt cB) * (∫ a in (0:ℝ)..cA, g a cB) -
        ∫ a in cA..(min L (L + cA - cB)), g a (a + cB - cA) * (-α + β - kb bt (a + cB - cA)) := by
  have hgc := continuous_gx hL.le hg
  have hk := continuous_kb bt
  set m := min L (L + cA - cB) with hm
  have hm1 : cA ≤ m := le_min hcAL.le (by linarith)
  have hm2 : m ≤ L := min_le_left _ _
  have h0 : ∀ a, chiB cA cB bt α β 0 a = max 0 (a - cA) + cB := chiB_zero
  set F := fun a => if chiB cA cB bt α β 0 a ∈ Ico 0 L then
        -(gx L g a (chiB cA cB bt α β 0 a) * dB cA cB bt α β a) else 0
  obtain ⟨I0, E0⟩ := piece (F := F) (G := fun a => -(gx L g a cB * (β - kb bt cB))) hcA
    (by fun_prop) (by
      intro a ha
      simp only [F, h0, max_eq_left (by linarith [ha.2] : a - cA ≤ 0), zero_add]
      rw [if_pos ⟨hcB.le, hcBL⟩]
      unfold dB; rw [if_neg (not_lt.2 ha.2.le), max_eq_left (by linarith [ha.2] : a - cA ≤ 0),
        zero_add]; ring)
  obtain ⟨I1, E1⟩ := piece (F := F)
    (G := fun a => -(gx L g a (a + cB - cA) * (-α + β - kb bt (a + cB - cA)))) hm1
    (by fun_prop) (by
      intro a ha
      have ham : a < L + cA - cB := lt_of_lt_of_le ha.2 (min_le_right _ _)
      simp only [F, h0, max_eq_right (by linarith [ha.1] : 0 ≤ a - cA)]
      rw [if_pos ⟨by linarith [ha.1], by linarith⟩]
      unfold dB; rw [if_pos ha.1, max_eq_right (by linarith [ha.1] : 0 ≤ a - cA)]; ring_nf)
  obtain ⟨I2, E2⟩ := piece (F := F) (G := fun _ => 0) hm2 (by fun_prop) (by
      intro a ha
      have hmL : m < L := lt_trans ha.1 ha.2
      have hmeq : m = L + cA - cB := by
        rcases min_choice L (L + cA - cB) with h | h
        · rw [← hm] at h; linarith
        · rw [← hm] at h; exact h
      have hcAa : cA < a := lt_of_le_of_lt hm1 ha.1
      simp only [F, h0, max_eq_right (by linarith : 0 ≤ a - cA)]
      rw [if_neg (fun h => by linarith [h.2, ha.1])])
  have hsplit : ∫ a in (0:ℝ)..L, F a = (∫ a in (0:ℝ)..cA, F a) + (∫ a in cA..m, F a) +
      ∫ a in m..L, F a := by
    rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals I1 I2,
      intervalIntegral.integral_add_adjacent_intervals I0 (I1.trans I2)]
  show ∫ a in (0:ℝ)..L, F a = _
  rw [hsplit, E0, E1, E2, intervalIntegral.integral_zero, add_zero]
  have c0 : ∫ a in (0:ℝ)..cA, -(gx L g a cB * (β - kb bt cB)) =
      -(β - kb bt cB) * ∫ a in (0:ℝ)..cA, g a cB := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_congr (g := fun a => g a cB) (fun a ha => by
      rw [uIcc_of_le hcA] at ha
      exact gx_eq ⟨ha.1, by linarith [ha.2]⟩ ⟨hcB.le, hcBL.le⟩)]
    ring
  have c1 : ∫ a in cA..m, -(gx L g a (a + cB - cA) * (-α + β - kb bt (a + cB - cA))) =
      -∫ a in cA..m, g a (a + cB - cA) * (-α + β - kb bt (a + cB - cA)) := by
    rw [intervalIntegral.integral_neg]
    congr 1
    refine intervalIntegral.integral_congr (fun a ha => ?_)
    rw [uIcc_of_le hm1] at ha
    have ham : a ≤ L + cA - cB := le_trans ha.2 (min_le_right _ _)
    rw [gx_eq ⟨by linarith [ha.1], le_trans ha.2 hm2⟩ ⟨by linarith [ha.1], by linarith⟩]
  rw [c0, c1]; ring

theorem massB_deriv {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hcA : 0 ≤ cA) (hcAL : cA < L) (hcB : 0 < cB) (hcBL : cB < L) (hbt : cB < bt) :
    Tendsto (fun ε => ((∫ q in SB cA cB bt α β ε ∩ typeSquare L, g q.1 q.2) -
        ∫ q in SB cA cB bt α β 0 ∩ typeSquare L, g q.1 q.2) / ε) (𝓝[>] 0)
      (𝓝 (-(β - kb bt cB) * (∫ a in (0:ℝ)..cA, g a cB) -
        ∫ a in cA..(min L (L + cA - cB)), g a (a + cB - cA) * (-α + β - kb bt (a + cB - cA)))) := by
  rw [← massB_value hL hg hcA hcAL hcB hcBL]
  exact massB_deriv_raw hL hg hcB hcBL hbt

end ScreeningTollsDamages.PERT

open MeasureTheory Set Filter Topology
open scoped ENNReal Interval

namespace ScreeningTollsDamages.PERT
open ScreeningTollsDamages ScreeningTollsDamages.Mechanism

variable {cA cB bt α β : ℝ}

lemma mem_SA0 (q : ℝ × ℝ) :
    q ∈ SA cA cB bt α β 0 ↔ (0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA) := by
  simp only [SA, UA, UB, zero_mul, add_zero, sub_zero]; rfl

lemma mem_SB0 (q : ℝ × ℝ) :
    q ∈ SB cA cB bt α β 0 ↔ (0 < q.2 - cB ∧ q.1 - cA < q.2 - cB) := by
  simp only [SB, UA, UB, zero_mul, add_zero, sub_zero]; rfl

lemma toll_util (q : ℝ × ℝ) : (tollMech cA cB).util q q = Ufun cA cB bt α β 0 q := by
  unfold Ufun
  rw [mmax_eq]
  simp only [Mechanism.util, tollMech, tollChoice, UA, UB, zero_mul, add_zero, sub_zero]
  split_ifs <;> simp [value]

lemma toll_paid (q : ℝ × ℝ) : (tollMech cA cB).paid q =
    (SA cA cB bt α β 0).indicator (fun _ => cA) q + (SB cA cB bt α β 0).indicator (fun _ => cB) q := by
  simp only [Mechanism.paid, tollMech, tollChoice]
  by_cases h1 : 0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA
  · have hA : q ∈ SA cA cB bt α β 0 := (mem_SA0 q).2 h1
    have hB : q ∉ SB cA cB bt α β 0 := SA_SB_disj q hA
    rw [if_pos h1, Set.indicator_of_mem hA, Set.indicator_of_notMem hB]; simp [h1]
  · have hA : q ∉ SA cA cB bt α β 0 := fun h => h1 ((mem_SA0 q).1 h)
    rw [if_neg h1, Set.indicator_of_notMem hA]
    by_cases h2 : 0 < q.2 - cB ∧ q.1 - cA < q.2 - cB
    · have hB : q ∈ SB cA cB bt α β 0 := (mem_SB0 q).2 h2
      rw [if_pos h2, Set.indicator_of_mem hB]; simp [h1, h2]
    · have hB : q ∉ SB cA cB bt α β 0 := fun h => h2 ((mem_SB0 q).1 h)
      rw [if_neg h2, Set.indicator_of_notMem hB]; simp

lemma masses_of_mc {L : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2) {sA sB : ℝ} (hsA : 0 ≤ sA) (hsB : 0 ≤ sB)
    (hmc : IsMarketClearing (typeSquare L) (densityMeasure L g) sA sB cA cB) :
    (∫ q in SA cA cB bt α β 0 ∩ typeSquare L, g q.1 q.2) = sA ∧
      (∫ q in SB cA cB bt α β 0 ∩ typeSquare L, g q.1 q.2) = sB := by
  obtain ⟨_, _, hA, hB⟩ := hmc
  rw [tollMech_A (bt := bt) (α := α) (β := β), density_apply hg hg0
    (measurableSet_SA.inter (measurableSet_typeSquare L)), inter_assoc, inter_self] at hA
  rw [tollMech_B (bt := bt) (α := α) (β := β), density_apply hg hg0
    (measurableSet_SB.inter (measurableSet_typeSquare L)), inter_assoc, inter_self] at hB
  have h0 : ∀ E : Set (ℝ × ℝ), MeasurableSet E → 0 ≤ ∫ q in E ∩ typeSquare L, g q.1 q.2 :=
    fun E hE => setIntegral_nonneg (hE.inter (measurableSet_typeSquare L)) (fun q hq => hg0 q hq.2)
  exact ⟨(ENNReal.ofReal_eq_ofReal_iff (h0 _ measurableSet_SA) hsA).1 hA,
    (ENNReal.ofReal_eq_ofReal_iff (h0 _ measurableSet_SB) hsB).1 hB⟩

lemma integral_mul_indicator {L : ℝ} {w : ℝ × ℝ → ℝ} (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (c : ℝ) :
    ∫ q in typeSquare L, w q * S.indicator (fun _ => c) q = c * ∫ q in S ∩ typeSquare L, w q := by
  have : (fun q => w q * S.indicator (fun _ => c) q) = S.indicator (fun q => c * w q) := by
    funext q; by_cases h : q ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  rw [this, setIntegral_indicator hS, integral_const_mul, inter_comm]

lemma integrableOn_mul_indicator {L : ℝ} {w : ℝ × ℝ → ℝ} (hw : IntegrableOn w (typeSquare L))
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (c : ℝ) :
    IntegrableOn (fun q => w q * S.indicator (fun _ => c) q) (typeSquare L) := by
  have : (fun q => w q * S.indicator (fun _ => c) q) = S.indicator (fun q => c * w q) := by
    funext q; by_cases h : q ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  rw [this]; exact (hw.const_mul c).indicator hS

lemma paid_integral {L : ℝ} {w : ℝ × ℝ → ℝ} (hw : IntegrableOn w (typeSquare L)) (ε : ℝ) :
    ∫ q in typeSquare L, w q * (pmech cA cB bt α β ε).paid q =
      (cA + ε * α) * (∫ q in SA cA cB bt α β ε ∩ typeSquare L, w q) +
      (cB + ε * β) * (∫ q in SB cA cB bt α β ε ∩ typeSquare L, w q) -
      ε * bt * (∫ q in (SB cA cB bt α β ε ∩ {q | q.2 < bt}) ∩ typeSquare L, w q) := by
  have hbt : MeasurableSet {q : ℝ × ℝ | q.2 < bt} := measurableSet_lt measurable_snd measurable_const
  have hS3 : MeasurableSet (SB cA cB bt α β ε ∩ {q : ℝ × ℝ | q.2 < bt}) := measurableSet_SB.inter hbt
  simp_rw [paid_formula, mul_sub, mul_add]
  have h12 : IntegrableOn (fun q => w q * (SA cA cB bt α β ε).indicator (fun _ => cA + ε * α) q +
      w q * (SB cA cB bt α β ε).indicator (fun _ => cB + ε * β) q) (typeSquare L) :=
    (integrableOn_mul_indicator hw _ measurableSet_SA _).add
      (integrableOn_mul_indicator hw _ measurableSet_SB _)
  rw [integral_sub h12 (integrableOn_mul_indicator hw _ hS3 _),
    integral_add (integrableOn_mul_indicator hw _ measurableSet_SA _)
      (integrableOn_mul_indicator hw _ measurableSet_SB _),
    integral_mul_indicator _ measurableSet_SA, integral_mul_indicator _ measurableSet_SB,
    integral_mul_indicator _ hS3]

lemma toll_paid_integral {L : ℝ} {w : ℝ × ℝ → ℝ} (hw : IntegrableOn w (typeSquare L)) :
    ∫ q in typeSquare L, w q * (tollMech cA cB).paid q =
      cA * (∫ q in SA cA cB bt α β 0 ∩ typeSquare L, w q) +
      cB * (∫ q in SB cA cB bt α β 0 ∩ typeSquare L, w q) := by
  simp_rw [toll_paid (bt := bt) (α := α) (β := β), mul_add]
  rw [integral_add (integrableOn_mul_indicator hw _ measurableSet_SA _)
      (integrableOn_mul_indicator hw _ measurableSet_SB _),
    integral_mul_indicator _ measurableSet_SA, integral_mul_indicator _ measurableSet_SB]

end ScreeningTollsDamages.PERT

open MeasureTheory Set Filter Topology
open scoped ENNReal Interval

namespace ScreeningTollsDamages.PERT
open ScreeningTollsDamages ScreeningTollsDamages.Mechanism

variable {f : ℝ → ℝ → ℝ} {cA cB bt α β : ℝ}

noncomputable def PBx (f : ℝ → ℝ → ℝ) (cA cB b : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..min 1 (b - cB + cA), gx 1 f t b

lemma continuous_PBx (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (typeSquare 1)) :
    Continuous (PBx f cA cB) := by
  have hc : Continuous (Function.uncurry (fun (b t : ℝ) => gx 1 f t b)) :=
    (continuous_gx zero_le_one hf).comp continuous_swap
  have := intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
    (a₀ := 0) hc
  exact this.comp (continuous_id.prodMk (by fun_prop : Continuous fun b : ℝ => min 1 (b - cB + cA)))

lemma PBx_eq {b : ℝ} (hb : cB - cA ≤ b) (hb1 : b ∈ Icc (0:ℝ) 1) :
    PBx f cA cB b = PB f cA cB b := by
  unfold PBx PB
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (le_min zero_le_one (by linarith))] at ht
  exact gx_eq ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩ hb1

lemma contOn_comp {g : ℝ → ℝ → ℝ} (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare 1))
    {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) {s : Set ℝ}
    (hs : ∀ x ∈ s, u x ∈ Icc (0:ℝ) 1 ∧ v x ∈ Icc (0:ℝ) 1) :
    ContinuousOn (fun x => g (u x) (v x)) s :=
  hg.comp (hu.prodMk hv).continuousOn (fun x hx => ⟨(hs x hx).1, (hs x hx).2⟩)

lemma SB0_slice (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (typeSquare 1))
    (hcA : 0 ≤ cA) (hcB : 0 < cB) (hcB1 : cB < 1) {c : ℝ} (hc : cB < c)
    (k : ℝ → ℝ) (hk : Continuous k) :
    ∫ q in (SB cA cB bt α β 0 ∩ {q | q.2 < c}) ∩ typeSquare 1, f q.1 q.2 * k q.2 =
      ∫ b in cB..min c 1, PB f cA cB b * k b := by
  have hS : MeasurableSet (SB cA cB bt α β 0 ∩ {q : ℝ × ℝ | q.2 < c}) :=
    measurableSet_SB.inter (measurableSet_lt measurable_snd measurable_const)
  have hw : IntegrableOn (fun q : ℝ × ℝ => f q.1 q.2 * k q.2) (typeSquare 1) :=
    (hf.mul (hk.comp continuous_snd).continuousOn).integrableOn_compact (isCompact_typeSquare 1)
  rw [slice_rep zero_le_one hw hS (fun _ => -1)
    (fun b => if cB < b ∧ b < c then b - cB + cA else -1) ?_]
  swap
  · intro a b ha hb
    simp only [Set.mem_inter_iff, mem_SB0, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, h2⟩
      split_ifs at h2 with h
      · exact ⟨⟨by linarith [h.1], by linarith⟩, h.2⟩
      · linarith [ha.1]
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨by linarith [ha.1], ?_⟩
      rw [if_pos ⟨by linarith, h3⟩]; linarith
  have hcl1 : clampL 1 (-1) = 0 := by unfold clampL; norm_num
  have hinner : ∀ b ∈ Icc (0:ℝ) 1,
      ∫ a in Ioc (clampL 1 (-1)) (clampL 1 (if cB < b ∧ b < c then b - cB + cA else -1)),
        f (a, b).1 (a, b).2 * k (a, b).2 =
      if cB < b ∧ b < c then PB f cA cB b * k b else 0 := by
    intro b hb
    rw [hcl1]
    split_ifs with h
    · have hcl : clampL 1 (b - cB + cA) = min 1 (b - cB + cA) := by
        unfold clampL; rw [max_eq_right (le_min zero_le_one (by linarith [h.1]))]
      rw [hcl, ← intervalIntegral.integral_of_le (le_min zero_le_one (by linarith [h.1]))]
      show ∫ x in (0:ℝ)..min 1 (b - cB + cA), f x b * k b = _
      rw [intervalIntegral.integral_mul_const]; rfl
    · rw [hcl1, Ioc_self, Measure.restrict_empty, integral_zero_measure]
  rw [setIntegral_congr_fun measurableSet_Icc hinner, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  set m := min c 1 with hm
  have hm1 : cB ≤ m := le_min hc.le hcB1.le
  have hm2 : m ≤ 1 := min_le_right _ _
  set F := fun b => if cB < b ∧ b < c then PB f cA cB b * k b else 0
  have hPBx := continuous_PBx (cA := cA) (cB := cB) hf
  obtain ⟨I0, E0⟩ := piece (F := F) (G := fun _ => 0) hcB.le (by fun_prop) (by
    intro b hb; simp only [F]; rw [if_neg (fun h => by linarith [h.1, hb.2])])
  obtain ⟨I1, E1⟩ := piece (F := F) (G := fun b => PBx f cA cB b * k b) hm1 (by fun_prop) (by
    intro b hb
    simp only [F]
    have hbc : b < c := lt_of_lt_of_le hb.2 (min_le_left _ _)
    rw [if_pos ⟨hb.1, hbc⟩, PBx_eq (by linarith [hb.1]) ⟨by linarith [hb.1], by linarith [hb.2]⟩])
  obtain ⟨I2, E2⟩ := piece (F := F) (G := fun _ => 0) hm2 (by fun_prop) (by
    intro b hb
    simp only [F]
    have hmc : m = c := by
      rcases min_choice c 1 with h | h
      · rw [← hm] at h; exact h
      · rw [← hm] at h; linarith [hb.1, hb.2]
    rw [if_neg (fun h => by linarith [h.2, hb.1])])
  rw [← intervalIntegral.integral_add_adjacent_intervals I0 (I1.trans I2),
    ← intervalIntegral.integral_add_adjacent_intervals I1 I2, E0, E1, E2,
    intervalIntegral.integral_zero, intervalIntegral.integral_zero, zero_add, add_zero]
  refine intervalIntegral.integral_congr (fun b hb => ?_)
  rw [uIcc_of_le hm1] at hb
  rw [PBx_eq (by linarith [hb.1]) ⟨by linarith [hb.1], le_trans hb.2 hm2⟩]

lemma PA_eq (hcB1 : cB < 1) : PA f cA cB cA = ∫ b in (0:ℝ)..cB, f cA b := by
  unfold PA z0; rw [show cA + cB - cA = cB by ring, min_eq_right hcB1.le]

lemma PB_eq (hcA1 : cA < 1) : PB f cA cB cB = ∫ a in (0:ℝ)..cA, f a cB := by
  unfold PB; rw [show cB - cB + cA = cA by ring, min_eq_right hcA1.le]

lemma z0_mem {a : ℝ} (hcA : 0 ≤ cA) (hcB : 0 ≤ cB) (ha : a ∈ uIcc cA (abarStar cA cB))
    (hle : cA ≤ abarStar cA cB) : a ∈ Icc (0:ℝ) 1 ∧ z0 cA cB a ∈ Icc (0:ℝ) 1 := by
  rw [uIcc_of_le hle] at ha
  have h1 : abarStar cA cB ≤ 1 := min_le_left _ _
  have h2 : abarStar cA cB ≤ 1 + cA - cB := min_le_right _ _
  unfold z0
  exact ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, ⟨by linarith [ha.1], by linarith [ha.2]⟩⟩

lemma int_z0 (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (typeSquare 1))
    (hcA : 0 ≤ cA) (hcB : 0 ≤ cB) (hle : cA ≤ abarStar cA cB) (k : ℝ → ℝ) (hk : Continuous k) :
    IntervalIntegrable (fun a => k a * f a (z0 cA cB a)) volume cA (abarStar cA cB) := by
  refine ContinuousOn.intervalIntegrable ?_
  refine hk.continuousOn.mul (contOn_comp hf continuous_id (by unfold z0; fun_prop) ?_)
  intro a ha; exact z0_mem hcA hcB ha hle

lemma A_paper (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (typeSquare 1))
    (hcA : 0 ≤ cA) (hcA1 : cA < 1) (hcB : 0 < cB) (hcB1 : cB < 1) :
    -α * (∫ b in (0:ℝ)..cB, f cA b) -
        ∫ b in cB..(min 1 (1 + cB - cA)), f (b - cB + cA) b * (α + (kb bt b - β)) =
      -α * (PA f cA cB cA + PAB f cA cB) + β * PAB f cA cB - Qterm f cA cB bt := by
  have hle : cA ≤ abarStar cA cB := le_min hcA1.le (by linarith)
  have hsub : ∫ b in cB..(min 1 (1 + cB - cA)), f (b - cB + cA) b * (α + (kb bt b - β)) =
      ∫ a in cA..abarStar cA cB,
        (α - β) * f a (z0 cA cB a) + max (bt - z0 cA cB a) 0 * f a (z0 cA cB a) := by
    have := intervalIntegral.integral_comp_add_right
      (fun b => f (b - cB + cA) b * (α + (kb bt b - β))) (cB - cA) (a := cA) (b := abarStar cA cB)
    have e1 : cA + (cB - cA) = cB := by ring
    have e2 : abarStar cA cB + (cB - cA) = min 1 (1 + cB - cA) := by
      unfold abarStar; rw [← min_add_add_right, min_comm]; congr 1 <;> ring
    rw [e1, e2] at this
    rw [← this]
    refine intervalIntegral.integral_congr (fun a _ => ?_)
    simp only [z0, kb]
    rw [show a + (cB - cA) - cB + cA = a by ring, show a + (cB - cA) = a + cB - cA by ring]
    ring
  rw [hsub, intervalIntegral.integral_add
    ((int_z0 hf hcA hcB.le hle (fun _ => 1) continuous_const).const_mul (α - β) |>.congr
      (fun x _ => by simp))
    (int_z0 hf hcA hcB.le hle (fun a => max (bt - z0 cA cB a) 0) (by unfold z0; fun_prop)),
    intervalIntegral.integral_const_mul, PA_eq hcB1]
  unfold PAB Qterm
  ring

lemma B_paper (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (typeSquare 1))
    (hcA : 0 ≤ cA) (hcA1 : cA < 1) (hcB : 0 < cB) (hcB1 : cB < 1) (hbt : cB < bt) :
    -(β - kb bt cB) * (∫ a in (0:ℝ)..cA, f a cB) -
        ∫ a in cA..(min 1 (1 + cA - cB)), f a (a + cB - cA) * (-α + β - kb bt (a + cB - cA)) =
      α * PAB f cA cB - β * (PAB f cA cB + PB f cA cB cB) + Qterm f cA cB bt +
        (bt - cB) * PB f cA cB cB := by
  have hle : cA ≤ abarStar cA cB := le_min hcA1.le (by linarith)
  have hk : kb bt cB = bt - cB := by unfold kb; rw [max_eq_left (by linarith)]
  have hcongr : ∫ a in cA..(min 1 (1 + cA - cB)), f a (a + cB - cA) * (-α + β - kb bt (a + cB - cA)) =
      ∫ a in cA..abarStar cA cB,
        (β - α) * f a (z0 cA cB a) - max (bt - z0 cA cB a) 0 * f a (z0 cA cB a) := by
    refine intervalIntegral.integral_congr (fun a _ => ?_)
    simp only [z0, kb]; ring
  rw [hcongr, intervalIntegral.integral_sub
    ((int_z0 hf hcA hcB.le hle (fun _ => 1) continuous_const).const_mul (β - α) |>.congr
      (fun x _ => by simp))
    (int_z0 hf hcA hcB.le hle (fun a => max (bt - z0 cA cB a) 0) (by unfold z0; fun_prop)),
    intervalIntegral.integral_const_mul, PB_eq hcA1, hk]
  unfold PAB Qterm
  ring

lemma Dfun_decomp (q : ℝ × ℝ) : Dfun cA cB bt α β q =
    (SA cA cB bt α β 0).indicator (fun _ => -α) q + (SB cA cB bt α β 0).indicator (fun _ => -β) q +
      kb bt q.2 * (SB cA cB bt α β 0 ∩ {q | q.2 < bt}).indicator (fun _ => 1) q := by
  unfold Dfun
  by_cases h1 : 0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA
  · have hA : q ∈ SA cA cB bt α β 0 := (mem_SA0 q).2 h1
    have hB : q ∉ SB cA cB bt α β 0 := SA_SB_disj q hA
    rw [if_pos h1, Set.indicator_of_mem hA, Set.indicator_of_notMem hB,
      Set.indicator_of_notMem (fun h => hB h.1)]; ring
  · have hA : q ∉ SA cA cB bt α β 0 := fun h => h1 ((mem_SA0 q).1 h)
    rw [if_neg h1, Set.indicator_of_notMem hA]
    by_cases h2 : 0 < q.2 - cB ∧ q.1 - cA < q.2 - cB
    · have hB : q ∈ SB cA cB bt α β 0 := (mem_SB0 q).2 h2
      rw [if_pos h2, Set.indicator_of_mem hB]
      by_cases h3 : q.2 < bt
      · rw [Set.indicator_of_mem (show q ∈ SB cA cB bt α β 0 ∩ {q | q.2 < bt} from ⟨hB, h3⟩)]
        ring
      · rw [Set.indicator_of_notMem (fun h => h3 h.2)]
        have : kb bt q.2 = 0 := by unfold kb; rw [max_eq_right (by linarith)]
        rw [this]; ring
    · have hB : q ∉ SB cA cB bt α β 0 := fun h => h2 ((mem_SB0 q).1 h)
      rw [if_neg h2, Set.indicator_of_notMem hB, Set.indicator_of_notMem (fun h => hB h.1)]; ring

lemma integral_Dfun {L : ℝ} {w : ℝ × ℝ → ℝ} (hw : ContinuousOn w (typeSquare L)) :
    ∫ q in typeSquare L, w q * Dfun cA cB bt α β q =
      -α * (∫ q in SA cA cB bt α β 0 ∩ typeSquare L, w q) -
        β * (∫ q in SB cA cB bt α β 0 ∩ typeSquare L, w q) +
        ∫ q in (SB cA cB bt α β 0 ∩ {q | q.2 < bt}) ∩ typeSquare L, w q * kb bt q.2 := by
  have hwi : IntegrableOn w (typeSquare L) := hw.integrableOn_compact (isCompact_typeSquare L)
  have hwk : IntegrableOn (fun q => w q * kb bt q.2) (typeSquare L) :=
    (hw.mul ((continuous_kb bt).comp continuous_snd).continuousOn).integrableOn_compact
      (isCompact_typeSquare L)
  have hS3 : MeasurableSet (SB cA cB bt α β 0 ∩ {q : ℝ × ℝ | q.2 < bt}) :=
    measurableSet_SB.inter (measurableSet_lt measurable_snd measurable_const)
  have heq : (fun q => w q * Dfun cA cB bt α β q) = fun q =>
      (w q * (SA cA cB bt α β 0).indicator (fun _ => -α) q +
        w q * (SB cA cB bt α β 0).indicator (fun _ => -β) q) +
      (w q * kb bt q.2) * (SB cA cB bt α β 0 ∩ {q | q.2 < bt}).indicator (fun _ => 1) q := by
    funext q; rw [Dfun_decomp]; ring
  have h12 : IntegrableOn (fun q => w q * (SA cA cB bt α β 0).indicator (fun _ => -α) q +
      w q * (SB cA cB bt α β 0).indicator (fun _ => -β) q) (typeSquare L) :=
    (integrableOn_mul_indicator hwi _ measurableSet_SA _).add
      (integrableOn_mul_indicator hwi _ measurableSet_SB _)
  rw [heq, integral_add h12 (integrableOn_mul_indicator hwk _ hS3 _),
    integral_add (integrableOn_mul_indicator hwi _ measurableSet_SA _)
      (integrableOn_mul_indicator hwi _ measurableSet_SB _),
    integral_mul_indicator _ measurableSet_SA, integral_mul_indicator _ measurableSet_SB,
    integral_mul_indicator _ hS3]
  ring

end ScreeningTollsDamages.PERT

open MeasureTheory Set Filter Topology
open scoped ENNReal Interval

namespace ScreeningTollsDamages.PERT
open ScreeningTollsDamages ScreeningTollsDamages.Mechanism

lemma partition3 {L : ℝ} {w : ℝ × ℝ → ℝ} (hw : IntegrableOn w (typeSquare L))
    (S1 S2 : Set (ℝ × ℝ)) (h1 : MeasurableSet S1) (h2 : MeasurableSet S2)
    (hd : ∀ q ∈ S1, q ∉ S2) :
    ∫ q in typeSquare L, w q = (∫ q in S1 ∩ typeSquare L, w q) + (∫ q in S2 ∩ typeSquare L, w q) +
      ∫ q in (S1 ∪ S2)ᶜ ∩ typeSquare L, w q := by
  have h3 : MeasurableSet (S1 ∪ S2)ᶜ := (h1.union h2).compl
  have e : (fun q => w q) = fun q => (w q * S1.indicator (fun _ => 1) q +
      w q * S2.indicator (fun _ => 1) q) + w q * (S1 ∪ S2)ᶜ.indicator (fun _ => 1) q := by
    funext q
    by_cases hq1 : q ∈ S1
    · have hq2 := hd q hq1
      rw [Set.indicator_of_mem hq1, Set.indicator_of_notMem hq2,
        Set.indicator_of_notMem (show q ∉ (S1 ∪ S2)ᶜ from fun h => h (Or.inl hq1))]; ring
    · by_cases hq2 : q ∈ S2
      · rw [Set.indicator_of_notMem hq1, Set.indicator_of_mem hq2,
          Set.indicator_of_notMem (show q ∉ (S1 ∪ S2)ᶜ from fun h => h (Or.inr hq2))]; ring
      · rw [Set.indicator_of_notMem hq1, Set.indicator_of_notMem hq2,
          Set.indicator_of_mem (show q ∈ (S1 ∪ S2)ᶜ from fun h => h.elim hq1 hq2)]; ring
  have i1 := integrableOn_mul_indicator hw S1 h1 1
  have i2 := integrableOn_mul_indicator hw S2 h2 1
  have i3 := integrableOn_mul_indicator hw _ h3 1
  have i12 : IntegrableOn (fun q => w q * S1.indicator (fun _ => 1) q +
      w q * S2.indicator (fun _ => 1) q) (typeSquare L) := i1.add i2
  conv_lhs => rw [e]
  rw [integral_add i12 i3, integral_add i1 i2, integral_mul_indicator _ h1,
    integral_mul_indicator _ h2, integral_mul_indicator _ h3]
  ring

section sliceL
variable {cA cB bt α β : ℝ}

noncomputable def PBxL (L : ℝ) (h : ℝ → ℝ → ℝ) (cA cB b : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..min L (b - cB + cA), gx L h t b

lemma continuous_PBxL {L : ℝ} (hL : 0 ≤ L) {h : ℝ → ℝ → ℝ}
    (hh : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (typeSquare L)) :
    Continuous (PBxL L h cA cB) := by
  have hc : Continuous (Function.uncurry (fun (b t : ℝ) => gx L h t b)) :=
    (continuous_gx hL hh).comp continuous_swap
  have := intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
    (a₀ := 0) hc
  exact this.comp (continuous_id.prodMk (by fun_prop : Continuous fun b : ℝ => min L (b - cB + cA)))

lemma PBxL_eq {L : ℝ} (hL : 0 ≤ L) {h : ℝ → ℝ → ℝ} {b : ℝ} (hb : cB - cA ≤ b)
    (hb1 : b ∈ Icc (0:ℝ) L) :
    PBxL L h cA cB b = ∫ t in (0:ℝ)..min L (b - cB + cA), h t b := by
  unfold PBxL
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (le_min hL (by linarith))] at ht
  exact gx_eq ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩ hb1

lemma SB0_sliceL {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ → ℝ}
    (hh : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (typeSquare L))
    (hcA : 0 ≤ cA) (hcB : 0 < cB) (hcBL : cB < L) {c : ℝ} (hc : cB < c)
    (k : ℝ → ℝ) (hk : Continuous k) :
    ∫ q in (SB cA cB bt α β 0 ∩ {q | q.2 < c}) ∩ typeSquare L, h q.1 q.2 * k q.2 =
      ∫ b in cB..min c L, (∫ a in (0:ℝ)..min L (b - cB + cA), h a b) * k b := by
  have hS : MeasurableSet (SB cA cB bt α β 0 ∩ {q : ℝ × ℝ | q.2 < c}) :=
    measurableSet_SB.inter (measurableSet_lt measurable_snd measurable_const)
  have hw : IntegrableOn (fun q : ℝ × ℝ => h q.1 q.2 * k q.2) (typeSquare L) :=
    (hh.mul (hk.comp continuous_snd).continuousOn).integrableOn_compact (isCompact_typeSquare L)
  rw [slice_rep hL.le hw hS (fun _ => -1)
    (fun b => if cB < b ∧ b < c then b - cB + cA else -1) ?_]
  swap
  · intro a b ha hb
    simp only [Set.mem_inter_iff, mem_SB0, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, h2⟩
      split_ifs at h2 with h
      · exact ⟨⟨by linarith [h.1], by linarith⟩, h.2⟩
      · linarith [ha.1]
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨by linarith [ha.1], ?_⟩
      rw [if_pos ⟨by linarith, h3⟩]; linarith
  have hcl1 : clampL L (-1) = 0 := by
    unfold clampL; rw [min_eq_right (by linarith)]; norm_num
  have hinner : ∀ b ∈ Icc (0:ℝ) L,
      ∫ a in Ioc (clampL L (-1)) (clampL L (if cB < b ∧ b < c then b - cB + cA else -1)),
        h (a, b).1 (a, b).2 * k (a, b).2 =
      if cB < b ∧ b < c then (∫ a in (0:ℝ)..min L (b - cB + cA), h a b) * k b else 0 := by
    intro b hb
    rw [hcl1]
    split_ifs with hh'
    · have hcl : clampL L (b - cB + cA) = min L (b - cB + cA) := by
        unfold clampL; rw [max_eq_right (le_min hL.le (by linarith [hh'.1]))]
      rw [hcl, ← intervalIntegral.integral_of_le (le_min hL.le (by linarith [hh'.1]))]
      show ∫ x in (0:ℝ)..min L (b - cB + cA), h x b * k b = _
      rw [intervalIntegral.integral_mul_const]
    · rw [hcl1, Ioc_self, Measure.restrict_empty, integral_zero_measure]
  rw [setIntegral_congr_fun measurableSet_Icc hinner, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hL.le]
  set m := min c L with hm
  have hm1 : cB ≤ m := le_min hc.le hcBL.le
  have hm2 : m ≤ L := min_le_right _ _
  set F := fun b => if cB < b ∧ b < c then (∫ a in (0:ℝ)..min L (b - cB + cA), h a b) * k b else 0
  have hPBx := continuous_PBxL (cA := cA) (cB := cB) hL.le hh
  obtain ⟨I0, E0⟩ := piece (F := F) (G := fun _ => 0) hcB.le (by fun_prop) (by
    intro b hb; simp only [F]; rw [if_neg (fun h => by linarith [h.1, hb.2])])
  obtain ⟨I1, E1⟩ := piece (F := F) (G := fun b => PBxL L h cA cB b * k b) hm1 (by fun_prop) (by
    intro b hb
    simp only [F]
    have hbc : b < c := lt_of_lt_of_le hb.2 (min_le_left _ _)
    rw [if_pos ⟨hb.1, hbc⟩, PBxL_eq hL.le (by linarith [hb.1])
      ⟨by linarith [hb.1], by linarith [hb.2]⟩])
  obtain ⟨I2, E2⟩ := piece (F := F) (G := fun _ => 0) hm2 (by fun_prop) (by
    intro b hb
    simp only [F]
    have hmc : m = c := by
      rcases min_choice c L with h | h
      · rw [← hm] at h; exact h
      · rw [← hm] at h; linarith [hb.1, hb.2]
    rw [if_neg (fun h => by linarith [h.2, hb.1])])
  rw [← intervalIntegral.integral_add_adjacent_intervals I0 (I1.trans I2),
    ← intervalIntegral.integral_add_adjacent_intervals I1 I2, E0, E1, E2,
    intervalIntegral.integral_zero, intervalIntegral.integral_zero, zero_add, add_zero]
  refine intervalIntegral.integral_congr (fun b hb => ?_)
  rw [uIcc_of_le hm1] at hb
  rw [PBxL_eq hL.le (by linarith [hb.1]) ⟨by linarith [hb.1], le_trans hb.2 hm2⟩]

end sliceL

lemma Ufun_anti {cA cB bt α β1 β2 ε : ℝ} (hε : 0 ≤ ε) (hβ : β1 ≤ β2) (q : ℝ × ℝ) :
    Ufun cA cB bt α β2 ε q ≤ Ufun cA cB bt α β1 ε q := by
  unfold Ufun UB
  have : ε * (kb bt q.2 - β2) ≤ ε * (kb bt q.2 - β1) := mul_le_mul_of_nonneg_left (by linarith) hε
  exact max_le_max le_rfl (max_le_max le_rfl (by linarith))

lemma none_sub {L cB bt β ε : ℝ} (q : ℝ × ℝ) (hq : q ∈ (SA 0 cB bt 0 β ε ∪ SB 0 cB bt 0 β ε)ᶜ)
    (hT : q ∈ typeSquare L) : q.1 = 0 := by
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hq
  obtain ⟨h1, h2⟩ := hq
  have hA : ¬ (0 < UA 0 0 ε q.1 ∧ UB cB bt β ε q.2 ≤ UA 0 0 ε q.1) := h1
  have hB : ¬ (0 < UB cB bt β ε q.2 ∧ UA 0 0 ε q.1 < UB cB bt β ε q.2) := h2
  have hle : UA 0 0 ε q.1 ≤ 0 := by
    by_contra hc
    push Not at hc
    by_cases h : UB cB bt β ε q.2 ≤ UA 0 0 ε q.1
    · exact hA ⟨hc, h⟩
    · push Not at h; exact hB ⟨by linarith, h⟩
  unfold UA at hle
  linarith [hT.1.1]

section corsec
variable {L : ℝ} {g lw : ℝ → ℝ → ℝ}

lemma box_pos (hL : 0 < L) (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hgpos : ∀ p ∈ Ioo 0 L ×ˢ Ioo 0 L, 0 < g p.1 p.2) {x y : ℝ} (hx : 0 < x) (hxL : x ≤ L)
    (hy : 0 < y) (hyL : y ≤ L) :
    0 < ∫ q in Ioo 0 x ×ˢ Ioo 0 y, g q.1 q.2 := by
  have hsub : Ioo 0 x ×ˢ Ioo 0 y ⊆ Ioo 0 L ×ˢ Ioo 0 L :=
    prod_mono (Ioo_subset_Ioo_right hxL) (Ioo_subset_Ioo_right hyL)
  have hm : MeasurableSet (Ioo (0:ℝ) x ×ˢ Ioo (0:ℝ) y) := measurableSet_Ioo.prod measurableSet_Ioo
  have hsubT : Ioo 0 x ×ˢ Ioo 0 y ⊆ typeSquare L :=
    hsub.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hint : IntegrableOn (fun q : ℝ × ℝ => g q.1 q.2) (Ioo 0 x ×ˢ Ioo 0 y) :=
    (hg.integrableOn_compact (isCompact_typeSquare L)).mono_set hsubT
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have : Function.support (fun q : ℝ × ℝ => g q.1 q.2) ∩ (Ioo 0 x ×ˢ Ioo 0 y) =
        Ioo 0 x ×ˢ Ioo 0 y := by
      apply inter_eq_right.2
      intro q hq; exact (hgpos q (hsub hq)).ne'
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith)).ne'
      (ENNReal.ofReal_pos.2 (by linarith)).ne'
  · filter_upwards [ae_restrict_mem hm] with q hq
    exact (hgpos q (hsub hq)).le

lemma cA_zero (hL : 0 < L) (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hgpos : ∀ p ∈ Ioo 0 L ×ˢ Ioo 0 L, 0 < g p.1 p.2) (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2)
    {sA sB cA cB : ℝ} (hsA : 0 < sA) (hsB : 0 < sB)
    (htot : ∫ q in typeSquare L, g q.1 q.2 = sA + sB)
    (hmc : IsMarketClearing (typeSquare L) (densityMeasure L g) sA sB cA cB)
    (hcB : 0 < cB) (hcBL : cB < L) : cA = 0 := by
  obtain ⟨hmA, hmB⟩ := masses_of_mc (bt := 0) (α := 0) (β := 0) hg hg0 hsA.le hsB.le hmc
  have hgi : IntegrableOn (fun q : ℝ × ℝ => g q.1 q.2) (typeSquare L) :=
    hg.integrableOn_compact (isCompact_typeSquare L)
  have hp := partition3 hgi (SA cA cB 0 0 0 0) (SB cA cB 0 0 0 0) measurableSet_SA
    measurableSet_SB (fun q hq => SA_SB_disj q hq)
  rw [htot, hmA, hmB] at hp
  have hN : ∫ q in (SA cA cB 0 0 0 0 ∪ SB cA cB 0 0 0 0)ᶜ ∩ typeSquare L, g q.1 q.2 = 0 := by
    linarith
  by_contra hne
  have hcA : 0 < cA := lt_of_le_of_ne hmc.1 (Ne.symm hne)
  have hbox := box_pos hL hg hgpos (lt_min hcA hL) (min_le_right _ _) hcB hcBL.le
  have hNm : MeasurableSet ((SA cA cB 0 0 0 0 ∪ SB cA cB 0 0 0 0)ᶜ ∩ typeSquare L) :=
    (measurableSet_SA.union measurableSet_SB).compl.inter (measurableSet_typeSquare L)
  have hsub : Ioo 0 (min cA L) ×ˢ Ioo 0 cB ⊆
      (SA cA cB 0 0 0 0 ∪ SB cA cB 0 0 0 0)ᶜ ∩ typeSquare L := by
    rintro q ⟨h1, h2⟩
    refine ⟨?_, ⟨⟨h1.1.le, by linarith [h1.2, min_le_right cA L]⟩, ⟨h2.1.le, by linarith [h2.2]⟩⟩⟩
    rintro (h | h)
    · rw [mem_SA0] at h; linarith [h.1, h1.2, min_le_left cA L]
    · rw [mem_SB0] at h; linarith [h.1, h2.2]
  have hmono := setIntegral_mono_set (μ := volume) (hgi.mono_set inter_subset_right)
    (by filter_upwards [ae_restrict_mem hNm] with q hq; exact hg0 q hq.2) hsub.eventuallyLE
  linarith

lemma massA_cont (hL : 0 ≤ L) (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (cA cB bt α ε : ℝ) :
    Continuous (fun β => ∫ q in SA cA cB bt α β ε ∩ typeSquare L, g q.1 q.2) := by
  have e : (fun β => ∫ q in SA cA cB bt α β ε ∩ typeSquare L, g q.1 q.2) =
      fun β => ∫ b in (0:ℝ)..L, Gf (gx L g) L (phiA cA cB bt α β ε b) b := by
    funext β
    exact mass_eq_Gf hL hg measurableSet_SA _ (fun a b _ _ => sand_A ε a b)
  rw [e]
  have hG := continuous_Gf (continuous_gx hL hg) L
  have hφ : Continuous (fun p : ℝ × ℝ => phiA cA cB bt α p.1 ε p.2) := by
    unfold phiA UB; have := continuous_kb bt; fun_prop
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact hG.comp (hφ.prodMk continuous_snd)

lemma wcont {cB : ℝ} (hcB : 0 ≤ cB) (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L)) :
    ContinuousOn (fun b => g (b - cB) b) (Icc cB L) := by
  have hc : Continuous (fun b : ℝ => (b - cB, b)) := by fun_prop
  refine hg.comp hc.continuousOn ?_
  intro b hb
  exact ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, ⟨by linarith [hb.1], hb.2⟩⟩

lemma wint {cB : ℝ} (hcB : 0 ≤ cB) (hcBL : cB ≤ L)
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L)) (k : ℝ → ℝ) (hk : Continuous k) :
    IntervalIntegrable (fun b => g (b - cB) b * k b) volume cB L :=
  ((wcont hcB hg).mul hk.continuousOn).intervalIntegrable_of_Icc hcBL

lemma PBxL_nonneg (hL : 0 ≤ L) (hlw0 : ∀ p ∈ typeSquare L, 0 ≤ lw p.1 p.2) {cB b : ℝ}
    (hb : cB ≤ b) : 0 ≤ PBxL L lw 0 cB b := by
  unfold PBxL
  refine intervalIntegral.integral_nonneg (le_min hL (by linarith)) (fun t _ => ?_)
  exact hlw0 (clampL L t, clampL L b)
    ⟨⟨clampL_nonneg L _, clampL_le hL _⟩, ⟨clampL_nonneg L _, clampL_le hL _⟩⟩

lemma PBxL_val (hL : 0 ≤ L) {cB b : ℝ} (hcB : 0 ≤ cB) (hb : b ∈ Icc cB L) :
    PBxL L lw 0 cB b = ∫ v in (0:ℝ)..(b - cB), lw v b := by
  rw [PBxL_eq hL (by linarith [hb.1]) ⟨by linarith [hb.1], hb.2⟩, add_zero,
    min_eq_right (by linarith [hb.2])]

lemma HB_eq (hL : 0 < L) (hlw : ContinuousOn (fun p : ℝ × ℝ => lw p.1 p.2) (typeSquare L))
    {cB : ℝ} (hcB : 0 < cB) (hcBL : cB < L) (bt β : ℝ) :
    ∫ q in SB 0 cB bt 0 β 0 ∩ typeSquare L, lw q.1 q.2 = ∫ b in cB..L, PBxL L lw 0 cB b := by
  have e : SB 0 cB bt 0 β 0 ∩ typeSquare L =
      (SB 0 cB bt 0 β 0 ∩ {q | q.2 < L + 1}) ∩ typeSquare L := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, show q.2 < L + 1 by linarith [h2.2.2]⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  have h := SB0_sliceL (bt := bt) (α := 0) (β := β) hL hlw le_rfl hcB hcBL
    (c := L + 1) (by linarith) (fun _ => (1:ℝ)) continuous_const
  simp only [mul_one] at h
  rw [e, h, min_eq_right (by linarith)]
  refine intervalIntegral.integral_congr (fun b hb => ?_)
  rw [uIcc_of_le hcBL.le] at hb
  rw [PBxL_eq hL.le (by linarith [hb.1]) ⟨by linarith [hb.1], hb.2⟩]

lemma K3_eq (hL : 0 < L) (hlw : ContinuousOn (fun p : ℝ × ℝ => lw p.1 p.2) (typeSquare L))
    {cB bt : ℝ} (hcB : 0 < cB) (hcBL : cB < L) (hbt : cB < bt) (hbtL : bt < L) (β : ℝ) :
    ∫ q in (SB 0 cB bt 0 β 0 ∩ {q | q.2 < bt}) ∩ typeSquare L, lw q.1 q.2 * kb bt q.2 =
      ∫ b in cB..L, PBxL L lw 0 cB b * kb bt b := by
  rw [SB0_sliceL (bt := bt) (α := 0) (β := β) hL hlw le_rfl hcB hcBL hbt (kb bt) (continuous_kb bt),
    min_eq_left hbtL.le]
  have hc : Continuous (fun b => PBxL L lw 0 cB b * kb bt b) :=
    (continuous_PBxL hL.le hlw).mul (continuous_kb bt)
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := bt)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h0 : ∫ b in bt..L, PBxL L lw 0 cB b * kb bt b = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun b hb => ?_)]
    · simp
    · rw [uIcc_of_le hbtL.le] at hb
      simp only
      unfold kb; rw [max_eq_right (by linarith [hb.1]), mul_zero]
  rw [h0, add_zero]
  refine intervalIntegral.integral_congr (fun b hb => ?_)
  rw [uIcc_of_le hbt.le] at hb
  rw [PBxL_eq hL.le (by linarith [hb.1]) ⟨by linarith [hb.1], by linarith [hb.2]⟩]

lemma cov_facts (hL : 0 < L) (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hgpos : ∀ p ∈ Ioo 0 L ×ˢ Ioo 0 L, 0 < g p.1 p.2) (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2)
    {cB bt : ℝ} (hcB : 0 < cB) (hcBL : cB < L)
    (hcov : 0 < condCov (fun b => g (b - cB) b)
      (fun b => (∫ v in (0:ℝ)..(b - cB), lw v b) / g (b - cB) b)
      (fun b => max (bt - b) 0) cB L) :
    0 < (∫ b in cB..L, g (b - cB) b) ∧
      0 < (∫ b in cB..L, PBxL L lw 0 cB b * kb bt b) -
        (∫ b in cB..L, g (b - cB) b * kb bt b) / (∫ b in cB..L, g (b - cB) b) *
          (∫ b in cB..L, PBxL L lw 0 cB b) := by
  set W := ∫ b in cB..L, g (b - cB) b with hWdef
  have hwpos : ∀ b ∈ Ioo cB L, 0 < g (b - cB) b := fun b hb =>
    hgpos (b - cB, b) ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, ⟨by linarith [hb.1], hb.2⟩⟩
  have e1 : ∫ b in cB..L, (∫ v in (0:ℝ)..(b - cB), lw v b) / g (b - cB) b * max (bt - b) 0 *
      g (b - cB) b = ∫ b in cB..L, PBxL L lw 0 cB b * kb bt b := by
    refine integral_congr_Ioo hcBL.le (fun b hb => ?_)
    have := (hwpos b hb).ne'
    rw [PBxL_val hL.le hcB.le ⟨hb.1.le, hb.2.le⟩]
    unfold kb; field_simp
  have e2 : ∫ b in cB..L, (∫ v in (0:ℝ)..(b - cB), lw v b) / g (b - cB) b * g (b - cB) b =
      ∫ b in cB..L, PBxL L lw 0 cB b := by
    refine integral_congr_Ioo hcBL.le (fun b hb => ?_)
    have := (hwpos b hb).ne'
    rw [PBxL_val hL.le hcB.le ⟨hb.1.le, hb.2.le⟩]
    field_simp
  have e3 : ∫ b in cB..L, max (bt - b) 0 * g (b - cB) b = ∫ b in cB..L, g (b - cB) b * kb bt b := by
    congr 1; funext b; unfold kb; ring
  unfold condCov at hcov
  rw [e1, e2, e3, ← hWdef] at hcov
  have hW0 : 0 ≤ W := intervalIntegral.integral_nonneg hcBL.le (fun b hb =>
    hg0 (b - cB, b) ⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, ⟨by linarith [hb.1], hb.2⟩⟩)
  have hW : 0 < W := by
    rcases hW0.eq_or_lt with h | h
    · rw [← h] at hcov; simp at hcov
    · exact h
  refine ⟨hW, ?_⟩
  have : (∫ b in cB..L, PBxL L lw 0 cB b * kb bt b) -
      (∫ b in cB..L, g (b - cB) b * kb bt b) / W * (∫ b in cB..L, PBxL L lw 0 cB b) =
      W * ((∫ b in cB..L, PBxL L lw 0 cB b * kb bt b) / W -
        (∫ b in cB..L, PBxL L lw 0 cB b) / W * ((∫ b in cB..L, g (b - cB) b * kb bt b) / W)) := by
    field_simp
  rw [this]; positivity

lemma limA (hL : 0 < L) (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    {cB bt : ℝ} (hcB : 0 < cB) (hcBL : cB < L) (β : ℝ) :
    Tendsto (fun ε => ((∫ q in SA 0 cB bt 0 β ε ∩ typeSquare L, g q.1 q.2) -
        ∫ q in SA 0 cB bt 0 β 0 ∩ typeSquare L, g q.1 q.2) / ε) (𝓝[>] 0)
      (𝓝 (β * (∫ b in cB..L, g (b - cB) b) - ∫ b in cB..L, g (b - cB) b * kb bt b)) := by
  have h := massA_deriv (cA := 0) (α := 0) (β := β) (bt := bt) hL hg le_rfl hL hcB hcBL
    (fun _ => le_rfl)
  convert h using 2
  rw [min_eq_left (by linarith)]
  simp only [add_zero, sub_zero, zero_add, neg_zero, zero_mul, zero_sub]
  have hi1 := wint hcB.le hcBL.le hg (kb bt) (continuous_kb bt)
  have hi2 := wint hcB.le hcBL.le hg (fun _ => (1:ℝ)) continuous_const
  simp only [mul_one] at hi2
  have : ∫ b in cB..L, g (b - cB) b * (kb bt b - β) =
      (∫ b in cB..L, g (b - cB) b * kb bt b) - β * ∫ b in cB..L, g (b - cB) b := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hi1 (hi2.const_mul β)]
    congr 1; funext b; ring
  rw [this]; ring

lemma limPhi (hL : 0 < L) (hlw : ContinuousOn (fun p : ℝ × ℝ => lw p.1 p.2) (typeSquare L))
    {cB bt : ℝ} (hcB : 0 < cB) (hcBL : cB < L) (hbt : cB < bt) (hbtL : bt < L) (β : ℝ) :
    Tendsto (fun ε => ((∫ q in typeSquare L, lw q.1 q.2 * Ufun 0 cB bt 0 β ε q) -
        ∫ q in typeSquare L, lw q.1 q.2 * Ufun 0 cB bt 0 β 0 q) / ε) (𝓝[>] 0)
      (𝓝 ((∫ b in cB..L, PBxL L lw 0 cB b * kb bt b) - β * ∫ b in cB..L, PBxL L lw 0 cB b)) := by
  have h := util_deriv hL.le hlw 0 cB bt 0 β
  rw [integral_Dfun hlw, HB_eq hL hlw hcB hcBL bt β, K3_eq hL hlw hcB hcBL hbt hbtL β] at h
  convert h using 2; ring

theorem cor_general (hL : 0 < L) (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hgpos : ∀ p ∈ Ioo 0 L ×ˢ Ioo 0 L, 0 < g p.1 p.2)
    (hlw : ContinuousOn (fun p : ℝ × ℝ => lw p.1 p.2) (typeSquare L))
    (hlwpos : ∀ p ∈ Ioo 0 L ×ˢ Ioo 0 L, 0 ≤ lw p.1 p.2)
    {sA sB : ℝ} (hsA : 0 < sA) (hsB : 0 < sB) (htot : ∫ q in typeSquare L, g q.1 q.2 = sA + sB)
    {cA cB : ℝ} (hmc : IsMarketClearing (typeSquare L) (densityMeasure L g) sA sB cA cB)
    (hcB : 0 < cB) (hcBL : cB < L) {bt : ℝ} (hbt : cB < bt) (hbtL : bt < L)
    (hcov : 0 < condCov (fun b => g (b - cB) b)
      (fun b => (∫ v in (0:ℝ)..(b - cB), lw v b) / g (b - cB) b)
      (fun b => max (bt - b) 0) cB L) :
    ∃ M : Mechanism, M.Feasible (typeSquare L) (densityMeasure L g) sA sB ∧
      (∫ q in typeSquare L, lw q.1 q.2 * (tollMech cA cB).util q q) <
        ∫ q in typeSquare L, lw q.1 q.2 * M.util q q := by
  have hg0 := nonneg_of_interior hL hg (fun p hp => (hgpos p hp).le)
  have hlw0 := nonneg_of_interior hL hlw hlwpos
  have hcA0 := cA_zero hL hg hgpos hg0 hsA hsB htot hmc hcB hcBL
  subst hcA0
  obtain ⟨hW, hG⟩ := cov_facts (bt := bt) hL hg hgpos hg0 hcB hcBL hcov
  set W := ∫ b in cB..L, g (b - cB) b with hWd
  set Q := ∫ b in cB..L, g (b - cB) b * kb bt b with hQd
  set A1 := ∫ b in cB..L, PBxL L lw 0 cB b * kb bt b with hA1d
  set A2 := ∫ b in cB..L, PBxL L lw 0 cB b with hA2d
  have hA2 : 0 ≤ A2 := intervalIntegral.integral_nonneg hcBL.le
    (fun b hb => PBxL_nonneg hL.le hlw0 hb.1)
  set β0 := Q / W with hβ0
  have hβW : β0 * W = Q := div_mul_cancel₀ Q hW.ne'
  set G := A1 - β0 * A2 with hGd
  set η := G / (2 * (A2 + 1)) with hηd
  have hη : 0 < η := by positivity
  have hηA : η * A2 ≤ G / 2 := by
    have e : η * A2 = G / 2 * (A2 / (A2 + 1)) := by rw [hηd]; field_simp
    rw [e]
    have : A2 / (A2 + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  have m0 : ∀ β, ∫ q in SA 0 cB bt 0 β 0 ∩ typeSquare L, g q.1 q.2 = sA := fun β =>
    (masses_of_mc (bt := bt) (α := 0) (β := β) hg hg0 hsA.le hsB.le hmc).1
  have lp := limA (bt := bt) hL hg hcB hcBL (β0 + η)
  have lm := limA (bt := bt) hL hg hcB hcBL (β0 - η)
  rw [m0] at lp lm
  have vp : 0 < (β0 + η) * W - Q := by
    have : (β0 + η) * W - Q = η * W := by rw [add_mul, hβW]; ring
    rw [this]; positivity
  have vm : (β0 - η) * W - Q < 0 := by
    have : (β0 - η) * W - Q = -(η * W) := by rw [sub_mul, hβW]; ring
    rw [this]; have := mul_pos hη hW; linarith
  have lΦ := limPhi hL hlw hcB hcBL hbt hbtL (β0 + η)
  have vΦ : 0 < A1 - (β0 + η) * A2 := by
    have : A1 - (β0 + η) * A2 = G - η * A2 := by rw [hGd]; ring
    rw [this]; linarith
  have hC : Tendsto (fun ε : ℝ => ε * (|β0| + η + |bt|)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous (fun ε : ℝ => ε * (|β0| + η + |bt|)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩⟩ :=
    ((((lp.eventually (lt_mem_nhds vp)).and (lm.eventually (gt_mem_nhds vm))).and
      (lΦ.eventually (lt_mem_nhds vΦ))).and (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1))).and
      (hC.eventually (gt_mem_nhds hcB)) |>.exists
  have hε : 0 < ε := e4.1
  have hhi : sA < ∫ q in SA 0 cB bt 0 (β0 + η) ε ∩ typeSquare L, g q.1 q.2 := by
    have := mul_pos e1 hε; rw [div_mul_cancel₀ _ hε.ne'] at this; linarith
  have hlo : ∫ q in SA 0 cB bt 0 (β0 - η) ε ∩ typeSquare L, g q.1 q.2 < sA := by
    have := mul_neg_of_neg_of_pos e2 hε; rw [div_mul_cancel₀ _ hε.ne'] at this; linarith
  have hΦ : (∫ q in typeSquare L, lw q.1 q.2 * Ufun 0 cB bt 0 (β0 + η) 0 q) <
      ∫ q in typeSquare L, lw q.1 q.2 * Ufun 0 cB bt 0 (β0 + η) ε q := by
    have := mul_pos e3 hε; rw [div_mul_cancel₀ _ hε.ne'] at this; linarith
  obtain ⟨βs, hβs, hfβ⟩ := intermediate_value_Icc (by linarith : β0 - η ≤ β0 + η)
    (massA_cont (g := g) hL.le hg 0 cB bt 0 ε).continuousOn ⟨hlo.le, hhi.le⟩
  have hfβ' : ∫ q in SA 0 cB bt 0 βs ε ∩ typeSquare L, g q.1 q.2 = sA := hfβ
  have k1 : -(ε * |β0|) - ε * η ≤ ε * βs := by
    have := mul_le_mul_of_nonneg_left
      (show -|β0| - η ≤ βs by linarith [neg_abs_le β0, hβs.1]) hε.le
    linarith [this, show ε * (-|β0| - η) = -(ε * |β0|) - ε * η by ring]
  have e5' : ε * |β0| + ε * η + ε * |bt| < cB := by
    linarith [e5, show ε * (|β0| + η + |bt|) = ε * |β0| + ε * η + ε * |bt| by ring]
  have k2 : ε * bt ≤ ε * |bt| := mul_le_mul_of_nonneg_left (le_abs_self bt) hε.le
  have k3 : 0 ≤ ε * |bt| := mul_nonneg hε.le (abs_nonneg _)
  have hB1 : 0 ≤ cB + ε * βs - ε * bt := by linarith
  have hB2 : 0 ≤ cB + ε * βs := by linarith
  have hT := measurableSet_typeSquare L
  refine ⟨pmech 0 cB bt 0 βs ε, ⟨wellFormed _ hε.le e4.2.le (by simp) hB1 hB2, isIC hε.le _,
    isIR _, ?_, ?_⟩, ?_⟩
  · rw [allocMass_A, density_apply hg hg0 (measurableSet_SA.inter hT), inter_assoc, inter_self,
      hfβ']
  · rw [allocMass_B, density_apply hg hg0 (measurableSet_SB.inter hT), inter_assoc, inter_self]
    apply ENNReal.ofReal_le_ofReal
    have hgi : IntegrableOn (fun q : ℝ × ℝ => g q.1 q.2) (typeSquare L) :=
      hg.integrableOn_compact (isCompact_typeSquare L)
    have hp := partition3 hgi (SA 0 cB bt 0 βs ε) (SB 0 cB bt 0 βs ε) measurableSet_SA
      measurableSet_SB (fun q hq => SA_SB_disj q hq)
    have hN : 0 ≤ ∫ q in (SA 0 cB bt 0 βs ε ∪ SB 0 cB bt 0 βs ε)ᶜ ∩ typeSquare L, g q.1 q.2 :=
      setIntegral_nonneg ((measurableSet_SA.union measurableSet_SB).compl.inter hT)
        (fun q hq => hg0 q hq.2)
    rw [htot, hfβ'] at hp
    linarith
  · have hint : ∀ β ε', IntegrableOn (fun q => lw q.1 q.2 * Ufun 0 cB bt 0 β ε' q)
        (typeSquare L) := fun β ε' =>
      (hlw.mul (continuous_Ufun _ _ _ _ _ _).continuousOn).integrableOn_compact
        (isCompact_typeSquare L)
    have eT : ∫ q in typeSquare L, lw q.1 q.2 * (tollMech 0 cB).util q q =
        ∫ q in typeSquare L, lw q.1 q.2 * Ufun 0 cB bt 0 (β0 + η) 0 q := by
      congr 1; funext q; rw [toll_util (bt := bt) (α := 0) (β := β0 + η)]
    have eM : ∫ q in typeSquare L, lw q.1 q.2 * (pmech 0 cB bt 0 βs ε).util q q =
        ∫ q in typeSquare L, lw q.1 q.2 * Ufun 0 cB bt 0 βs ε q := by
      congr 1; funext q; exact congrArg (lw q.1 q.2 * ·) (util_self q)
    rw [eT, eM]
    have hle : ∫ q in typeSquare L, lw q.1 q.2 * Ufun 0 cB bt 0 (β0 + η) ε q ≤
        ∫ q in typeSquare L, lw q.1 q.2 * Ufun 0 cB bt 0 βs ε q :=
      setIntegral_mono_on (hint _ _) (hint _ _) hT
        (fun q hq => mul_le_mul_of_nonneg_left (Ufun_anti hε.le hβs.2 q) (hlw0 q hq))
    linarith

lemma util_ind' (N : Mechanism) (q : ℝ × ℝ) : N.util q q =
    {q | N.good q = some Good.A}.indicator (fun q => N.qual q * q.1 - N.toll q) q +
    {q | N.good q = some Good.B}.indicator (fun q => N.qual q * q.2 - N.toll q) q := by
  simp only [Mechanism.util, Set.indicator, Set.mem_ofPred_eq]
  rcases h : N.good q with _ | ⟨_ | _⟩ <;> simp [value]

lemma util_meas' {T : Set (ℝ × ℝ)} (N : Mechanism) (h : N.WellFormed T) :
    Measurable (fun q => N.util q q) := by
  obtain ⟨_, ht, hq, hA, hB⟩ := h
  simp_rw [util_ind']
  exact (((hq.mul measurable_fst).sub ht).indicator hA).add
    (((hq.mul measurable_snd).sub ht).indicator hB)

lemma util_bound' (N : Mechanism) (hWF : N.WellFormed (typeSquare L))
    (hIR : N.IsIR (typeSquare L)) (q : ℝ × ℝ) (hq : q ∈ typeSquare L) : |N.util q q| ≤ L := by
  obtain ⟨ht0, hq0, hq1⟩ := hWF.1 q hq
  have hu0 := hIR q hq
  obtain ⟨⟨ha0, ha1⟩, hb0, hb1⟩ := hq
  have hL : 0 ≤ L := le_trans ha0 ha1
  have hu := hu0
  simp only [Mechanism.util] at hu ⊢
  rcases h : N.good q with _ | ⟨_ | _⟩
  · simp [hL]
  · simp only [h, value] at hu ⊢
    rw [abs_of_nonneg hu]; nlinarith
  · simp only [h, value] at hu ⊢
    rw [abs_of_nonneg hu]; nlinarith

lemma integrable_util (hlw : ContinuousOn (fun p : ℝ × ℝ => lw p.1 p.2) (typeSquare L))
    (N : Mechanism) (hWF : N.WellFormed (typeSquare L)) (hIR : N.IsIR (typeSquare L)) :
    IntegrableOn (fun q => lw q.1 q.2 * N.util q q) (typeSquare L) := by
  obtain ⟨Cw, hCw0, hCw⟩ := bound_on_T hlw
  refine IntegrableOn.of_bound (volume_typeSquare_lt_top L) ?_ (Cw * L) ?_
  · exact (hlw.aestronglyMeasurable (measurableSet_typeSquare L)).mul
      (util_meas' N hWF).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (measurableSet_typeSquare L)] with q hq
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCw q hq) (util_bound' N hWF hIR q hq) (abs_nonneg _) hCw0

theorem cor_final (hL : 0 < L) (wt : ℝ × ℝ → ℝ) (hwt : ∀ q : ℝ × ℝ, g q.1 q.2 * wt q = lw q.1 q.2)
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hgpos : ∀ p ∈ Ioo 0 L ×ˢ Ioo 0 L, 0 < g p.1 p.2)
    (hlw : ContinuousOn (fun p : ℝ × ℝ => lw p.1 p.2) (typeSquare L))
    (hlwpos : ∀ p ∈ Ioo 0 L ×ˢ Ioo 0 L, 0 ≤ lw p.1 p.2)
    {sA sB : ℝ} (hsA : 0 < sA) (hsB : 0 < sB) (htot : ∫ q in typeSquare L, g q.1 q.2 = sA + sB)
    {cA cB : ℝ} (hmc : IsMarketClearing (typeSquare L) (densityMeasure L g) sA sB cA cB)
    (hcB : 0 < cB) (hcBL : cB < L) {bt : ℝ} (hbt : cB < bt) (hbtL : bt < L)
    (hcov : 0 < condCov (fun b => g (b - cB) b)
      (fun b => (∫ v in (0:ℝ)..(b - cB), lw v b) / g (b - cB) b)
      (fun b => max (bt - b) 0) cB L) :
    DamagesOptimal (typeSquare L) (densityMeasure L g) sA sB wt 0 := by
  have hg0 := nonneg_of_interior hL hg (fun p hp => (hgpos p hp).le)
  have hlw0 := nonneg_of_interior hL hlw hlwpos
  obtain ⟨M, hM, hlt⟩ := cor_general hL hg hgpos hlw hlwpos hsA hsB htot hmc hcB hcBL hbt hbtL hcov
  have key : ∀ N : Mechanism, wObjective (densityMeasure L g) wt 0 N =
      ∫ q in typeSquare L, lw q.1 q.2 * N.util q q := by
    intro N; unfold wObjective; rw [integral_density hg hg0]
    congr 1; funext q; rw [← hwt q]; ring
  refine ⟨M, hM, fun M' hM' hND => ?_⟩
  rw [key, key]
  refine lt_of_le_of_lt ?_ hlt
  have eT : ∫ q in typeSquare L, lw q.1 q.2 * (tollMech cA cB).util q q =
      ∫ q in typeSquare L, lw q.1 q.2 * Ufun cA cB 0 0 0 0 q := by
    congr 1; funext q; rw [toll_util (bt := 0) (α := 0) (β := 0)]
  rw [eT]
  refine setIntegral_mono_on (integrable_util hlw M' hM'.1 hM'.2.2.1)
    ((hlw.mul (continuous_Ufun _ _ _ _ _ _).continuousOn).integrableOn_compact
      (isCompact_typeSquare L)) (measurableSet_typeSquare L) (fun q hq => ?_)
  apply mul_le_mul_of_nonneg_left _ (hlw0 q hq)
  have hu := Gen.undamaged_le hL g hg hg0 hgpos sA sB cA cB hsA hsB hmc M' hM' hND q hq
  refine le_trans hu ?_
  unfold Ufun UA UB
  simp only [zero_mul, sub_zero, add_zero]
  exact max_le (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _))
    (max_le (le_max_of_le_right (le_max_right _ _)) (le_max_left _ _))

lemma weight_nonneg {X : Type*} [MeasurableSpace X] (μF : Measure X) (φ : X → ℝ × ℝ) (r : X → ℝ)
    (hr : ∀ᵐ x ∂μF, 0 ≤ r x) (hL : 0 < L)
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2) (lam : ℝ → ℝ → ℝ)
    (hlw : ContinuousOn (fun p : ℝ × ℝ => lam p.1 p.2 * g p.1 p.2) (typeSquare L))
    (hrep : ∀ S : Set (ℝ × ℝ), MeasurableSet S →
      ∫ x in φ ⁻¹' S, r x ∂μF = ∫ q in S, lam q.1 q.2 ∂(densityMeasure L g)) :
    ∀ p ∈ Ioo 0 L ×ˢ Ioo 0 L, 0 ≤ lam p.1 p.2 * g p.1 p.2 := by
  intro p hp
  by_contra hneg
  push Not at hneg
  set c := lam p.1 p.2 * g p.1 p.2 / 2 with hcd
  have hc : c < 0 := by rw [hcd]; linarith
  have hI : IsOpen (Ioo (0:ℝ) L ×ˢ Ioo (0:ℝ) L) := isOpen_Ioo.prod isOpen_Ioo
  have hIT : Ioo (0:ℝ) L ×ˢ Ioo (0:ℝ) L ⊆ typeSquare L :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hU := (hlw.mono hIT).isOpen_inter_preimage hI (isOpen_Iio (a := c))
  have hpU : p ∈ Ioo (0:ℝ) L ×ˢ Ioo (0:ℝ) L ∩
      (fun p : ℝ × ℝ => lam p.1 p.2 * g p.1 p.2) ⁻¹' Iio c :=
    ⟨hp, show lam p.1 p.2 * g p.1 p.2 < c by rw [hcd]; linarith⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU p hpU
  have hKU : Metric.closedBall p (δ / 2) ⊆ Ioo (0:ℝ) L ×ˢ Ioo (0:ℝ) L ∩
      (fun p : ℝ × ℝ => lam p.1 p.2 * g p.1 p.2) ⁻¹' Iio c :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hKm : MeasurableSet (Metric.closedBall p (δ / 2)) := Metric.isClosed_closedBall.measurableSet
  have hKT : Metric.closedBall p (δ / 2) ⊆ typeSquare L := fun q hq => hIT (hKU hq).1
  have h1 := hrep _ hKm
  rw [setIntegral_density hg hg0 hKm, inter_eq_left.2 hKT] at h1
  have h2 : 0 ≤ ∫ x in φ ⁻¹' Metric.closedBall p (δ / 2), r x ∂μF :=
    integral_nonneg_of_ae (ae_restrict_of_ae hr)
  have hvol : 0 < volume.real (Metric.closedBall p (δ / 2)) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume p (by linarith)).ne'
      measure_closedBall_lt_top.ne
  have h3 : ∫ q in Metric.closedBall p (δ / 2), g q.1 q.2 * lam q.1 q.2 ≤
      ∫ q in Metric.closedBall p (δ / 2), c := by
    refine setIntegral_mono_on ?_ ?_ hKm (fun q hq => ?_)
    · have : IntegrableOn (fun q : ℝ × ℝ => lam q.1 q.2 * g q.1 q.2)
          (Metric.closedBall p (δ / 2)) :=
        (hlw.integrableOn_compact (isCompact_typeSquare L)).mono_set hKT
      exact this.congr_fun (fun q _ => by ring) hKm
    · exact integrableOn_const measure_closedBall_lt_top.ne
    · have := (hKU hq).2
      simp only [mem_preimage, mem_Iio] at this
      linarith [mul_comm (g q.1 q.2) (lam q.1 q.2)]
  rw [setIntegral_const, smul_eq_mul] at h3
  have := mul_neg_of_pos_of_neg hvol hc
  linarith

end corsec

end ScreeningTollsDamages.PERT

open ScreeningTollsDamages ScreeningTollsDamages.Mechanism MeasureTheory

theorem solution (Ftil : MeasureTheory.Measure (ℝ × ℝ × ℝ)) (rlo rhi : ℝ)
    (g lam : ℝ → ℝ → ℝ) (hmod : TollCostModel Ftil rlo rhi g lam) (sA sB : ℝ)
    (hsA : 0 < sA) (hsB : 0 < sB) (hsum : sA + sB = 1)
    (hg : ∀ p ∈ Set.Ioo 0 (1 / rlo) ×ˢ Set.Ioo 0 (1 / rlo), 0 < g p.1 p.2)
    (hgL : ∃ K : NNReal, LipschitzOnWith K (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare (1 / rlo)))
    (hlgL : ∃ K : NNReal,
      LipschitzOnWith K (fun p : ℝ × ℝ => lam p.1 p.2 * g p.1 p.2) (typeSquare (1 / rlo)))
    (cA cB : ℝ)
    (hmc : IsMarketClearing (typeSquare (1 / rlo)) (densityMeasure (1 / rlo) g) sA sB cA cB)
    (hcB : 0 < cB) (hcB1 : cB < 1 / rlo) (bt : ℝ) (hbt : cB < bt) (hbt1 : bt < 1 / rlo)
    (h20 : 0 < condCov (fun b => g (b - cB) b) (fun b => wAntiHazardA g lam (b - cB) b)
      (fun b => max (bt - b) 0) cB (1 / rlo)) :
    DamagesOptimal (typeSquare (1 / rlo)) (densityMeasure (1 / rlo) g) sA sB
      (fun q => lam q.1 q.2) 0 := by
  obtain ⟨hr, _, hP, hbox, _, hmap, hrep⟩ := hmod
  haveI := hP
  have hL : 0 < 1 / rlo := by positivity
  obtain ⟨K1, hK1⟩ := hgL
  obtain ⟨K2, hK2⟩ := hlgL
  have hgc := hK1.continuousOn
  have hlwc := hK2.continuousOn
  have hg0 := ScreeningTollsDamages.PERT.nonneg_of_interior hL hgc (fun p hp => (hg p hp).le)
  have hrnn : ∀ᵐ p ∂Ftil, 0 ≤ p.2.2 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbox] with p hp
    simp only [Set.mem_compl_iff, not_not] at hp
    exact le_trans hr.le hp.2.2.1
  have hlw0 := ScreeningTollsDamages.PERT.weight_nonneg Ftil costTransform (fun p => p.2.2) hrnn
    hL hgc hg0 lam hlwc hrep
  have htot : ∫ q in typeSquare (1 / rlo), g q.1 q.2 = sA + sB := by
    have hmeas : Measurable costTransform := by unfold costTransform; fun_prop
    have h1 : densityMeasure (1 / rlo) g Set.univ = 1 := by
      rw [← hmap, Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]
    rw [ScreeningTollsDamages.PERT.density_apply hgc hg0 MeasurableSet.univ, Set.univ_inter] at h1
    rw [hsum]; exact ENNReal.ofReal_eq_one.1 h1
  exact ScreeningTollsDamages.PERT.cor_final (lw := fun a b => lam a b * g a b) hL
    (fun q => lam q.1 q.2) (fun q => mul_comm _ _) hgc hg hlwc hlw0 hsA hsB htot hmc hcB hcB1
    hbt hbt1 h20
