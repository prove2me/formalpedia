-- Prove2me | solution 1 for PlaceboDiscontinuity.lemma_F_8
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:53:02.627063+00:00
-- url     : https://prove2.me/submissions/635c30ec-e2ad-48c6-8073-cc50e89a17ac

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Set Matrix PlaceboDiscontinuity

noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {O : Design q} {P : Measure Ω}
    {X : ℕ → Ω → Obs q} {K : ℝ → ℝ} {ε c : ℝ}

private theorem lawD_prob (O : Design q) : IsProbabilityMeasure O.lawD := by
  constructor
  rw [Design.lawD, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact O.fD_total

private theorem probLaw (O : Design q) : IsProbabilityMeasure O.law := by
  let := lawD_prob O
  unfold Design.law
  infer_instance

private theorem bandwidth (hc : 0 < c) :
    Tendsto (bwSeq c) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_zero, Function.comp_def] using!
      ((tendsto_rpow_neg_atTop (show 0 < (1 / 5 : ℝ) by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul c
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change 0 < c * (n : ℝ) ^ (-(1/5 : ℝ))
    positivity

private def weight (K : ℝ → ℝ) (d₀ h : ℝ) (k : ℕ) (d : ℝ) : ℝ :=
  h⁻¹ * (if d₀ ≤ d then 1 else 0) * K (|d - d₀| / h) * ((d - d₀) / h) ^ k

private theorem wt_meas (hk : Assumption8 K) (d₀ h : ℝ) (k : ℕ) :
    Measurable (weight K d₀ h k) := by
  have hK := hk.2.2.2.2.2
  unfold weight
  have hs : Measurable (fun d : ℝ => if d₀ ≤ d then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  exact ((measurable_const.mul hs).mul (hK.comp (by fun_prop))).mul (by fun_prop)

private theorem wt_bound (hk : Assumption8 K) (k : ℕ) :
    ∃ B : ℝ, ∀ d₀ h d : ℝ, 0 < h → |weight K d₀ h k d| ≤ B / h := by
  obtain ⟨C,hC⟩ := hk.2.2.1
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  have hC0 := (hk.1 0).trans (hC 0)
  refine ⟨C * |R| ^ k, fun d₀ h d hh => ?_⟩
  by_cases hd : d₀ ≤ d
  · rw [weight, if_pos hd, mul_one, abs_mul, abs_mul, abs_of_nonneg (hk.1 _),
        abs_inv, abs_of_pos hh, abs_pow, abs_div, abs_of_pos hh, div_eq_inv_mul (C * _),
        mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hr : R < |d - d₀| / h
    · rw [hR (|d - d₀| / h) (hr.trans_le (le_abs_self _)), zero_mul]; positivity
    · exact mul_le_mul (hC _) (pow_le_pow_left₀ (by positivity)
        ((le_of_not_gt hr).trans (le_abs_self _)) _) (by positivity) hC0
  · simp only [weight, if_neg hd, mul_zero, zero_mul, abs_zero]; positivity

private theorem rescale (O : Design q) {h : ℝ} (hh : 0 < h) (k : ℕ) (A : ℝ → ℝ) :
    (∫ d, weight K O.dstar h k d * A d ∂O.lawD) =
      ∫ u in Ioi (0 : ℝ), u^k * K u * (O.fD (O.dstar + h*u) * A (O.dstar + h*u)) := by
  rw [Design.lawD, integral_withDensity_eq_integral_toReal_smul O.fD_measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (O.fD_nonneg _), smul_eq_mul]
  rw [← integral_add_left_eq_self _ O.dstar]
  let F := fun t : ℝ => O.fD (O.dstar+t) * (weight K O.dstar h k (O.dstar+t) * A (O.dstar+t))
  have scale : (∫ t, F t) = ∫ u, h * F (h*u) := by
    rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
        abs_of_pos (inv_pos.mpr hh), ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  rw [scale, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with u hu
  rcases lt_or_gt_of_ne hu with hu | hu
  · have hneg := mul_neg_of_pos_of_neg hh hu
    rw [Set.indicator_of_notMem (show u ∉ Ioi 0 from hu.not_gt)]
    simp [F, weight, hneg.not_ge]
  · have hp := mul_pos hh hu
    rw [Set.indicator_of_mem (mem_Ioi.mpr hu)]
    simp only [F, weight, if_pos (show O.dstar ≤ O.dstar + h*u by linarith),
      add_sub_cancel_left, abs_of_pos hp, mul_div_cancel_left₀ _ hh.ne']
    field_simp

private theorem moment (hk : Assumption8 K) (hc : 0 < c) (he : 0 < ε)
    (hf : O.Assumption7c ε) (hl : HasSideLim Side.plus (fun t => O.fD (O.dstar + t)))
    (k : ℕ) (A : ℕ → ℝ → ℝ) (hA : ∀ n, Measurable (A n))
    (hb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dplus O.dstar ε, |A n d| ≤ N)
    (L : ℝ) (ht : ∀ u > 0, Tendsto (fun n => A n (O.dstar + bwSeq c n * u)) atTop (𝓝 L)) :
    Tendsto (fun n => ∫ d, weight K O.dstar (bwSeq c n) k d * A n d ∂O.lawD)
      atTop (𝓝 (O.fSide Side.plus * kgam K Side.plus k 1 * L)) := by
  obtain ⟨C,hC⟩ := hk.2.2.1
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  obtain ⟨D,hD⟩ := hf.1
  obtain ⟨N,hN⟩ := hb
  have hK := hk.2.2.2.2.2
  have hd := O.fD_measurable
  have hh := bandwidth hc
  have hp : ∀ᶠ n in atTop, 0 < bwSeq c n := hh.eventually self_mem_nhdsWithin
  let F := fun n (u : ℝ) => u ^ k * K u *
    (O.fD (O.dstar + bwSeq c n * u) * A n (O.dstar + bwSeq c n * u))
  let B := (Icc 0 |R|).indicator (fun _ : ℝ => |R| ^ k * |C| * (|D| * |N|))
  have hi : Integrable B volume := by
    unfold B
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (measure_Icc_lt_top.ne)
  have hres : (fun n => ∫ u in Ioi (0:ℝ), F n u) =ᶠ[atTop]
      (fun n => ∫ d, weight K O.dstar (bwSeq c n) k d * A n d ∂O.lawD) := by
    filter_upwards [hp] with n hn using (rescale O hn k (A n)).symm
  apply Tendsto.congr' hres
  have heq : O.fSide Side.plus * kgam K Side.plus k 1 * L =
      ∫ u in Ioi (0:ℝ), u^k * K u * (O.fSide Side.plus * L) := by
    rw [integral_mul_const, kgam, halfLine]; simp only [pow_one]; ring
  rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hi.integrableOn ?_
  · exact Eventually.of_forall fun n => (show Measurable (F n) by unfold F; fun_prop).aestronglyMeasurable
  · have hsmall := (show Tendsto (fun n => bwSeq c n * |R|) atTop (𝓝 0) by
      simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const |R|).eventually (gt_mem_nhds he)
    filter_upwards [hsmall,hp,hN] with n hn hpos hN'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change 0 < u at hu
    by_cases hur : u ≤ |R|
    · have hmem : O.dstar + bwSeq c n * u ∈ Dplus O.dstar ε :=
        ⟨lt_add_of_pos_right _ (mul_pos hpos hu), add_lt_add_right
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hur hpos.le) hn) _⟩
      rw [show B u = _ from Set.indicator_of_mem (s := Icc 0 |R|) ⟨hu.le, hur⟩ _]
      simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hu]
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ hu.le hur k)
        ((abs_of_nonneg (hk.1 u)).le.trans ((hC _).trans (le_abs_self _)))
        (by positivity) (by positivity)) (mul_le_mul
        ((hD _ (Or.inr hmem)).trans (le_abs_self _)) ((hN' _ hmem).trans (le_abs_self _))
        (by positivity) (by positivity)) (by positivity) (by positivity)
    · simp [F, B, hR u (by rw [abs_of_pos hu]; exact (le_abs_self _).trans_lt (lt_of_not_ge hur)), hur]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have htu : Tendsto (fun n => bwSeq c n * u) atTop (𝓝[>] (0:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const u, ?_⟩
      filter_upwards [hp] with n hn using mul_pos hn hu
    have hfd : Tendsto (fun t => O.fD (O.dstar + t)) (𝓝[>] 0) (𝓝 (O.fSide Side.plus)) := by
      obtain ⟨l,htl⟩ := hl
      change Tendsto _ (𝓝[>] 0) _ at htl
      simpa only [Design.fSide, sideLim, sideFilter, htl.limUnder_eq] using htl
    exact ((hfd.comp htu).mul (ht u hu)).const_mul _

private theorem iid_concentrate (hX : IsIIDSample P X O) (f : ℕ → Obs q → ℝ)
    (hf : ∀ n, Measurable (f n)) (B : ℕ → ℝ)
    (hb : ∀ᶠ n in atTop, ∀ o, |f n o| ≤ B n)
    (hB : Tendsto (fun n => (B n)^2 / n) atTop (𝓝 0))
    (L : ℝ) (ht : Tendsto (fun n => ∫ o, f n o ∂O.law) atTop (𝓝 L)) :
    ConvInProb P (fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f n (X i ω)) L := by
  let := hX.1
  intro δ hδ
  have hd : 0 < δ / 2 := by positivity
  have hlim : Tendsto (fun n => ENNReal.ofReal (B n ^ 2 / n / (δ/2)^2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hB.div_const ((δ/2)^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hb, eventually_gt_atTop 0, (Metric.tendsto_nhds.mp ht) _ hd] with n hbn hn hmean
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
  have hv : variance S P ≤ B n ^ 2 / n := by
    have hv' : ∀ i, variance (Y i) P ≤ B n ^ 2 := by
      intro i
      apply (variance_le_expectation_sq (hY i).1).trans
      simpa using (integral_mono (hY i).integrable_sq (integrable_const (B n ^ 2))
        (fun ω => by simpa [Y] using pow_le_pow_left₀ (abs_nonneg _) (hbn (X i ω)) 2))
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

private theorem scalar (hX : IsIIDSample P X O) (hk : Assumption8 K) (hc : 0 < c)
    (he : 0 < ε) (hf : O.Assumption7c ε) (hl : O.MeanLimits) (k : ℕ) :
    ConvInProb P (fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      weight K O.dstar (bwSeq c n) k (X i ω).D) (O.fSide Side.plus * kgam K Side.plus k 1) := by
  let := lawD_prob O
  let := probLaw O
  obtain ⟨B,hB⟩ := wt_bound hk k
  have hp : ∀ᶠ n in atTop, 0 < bwSeq c n := (bandwidth hc).eventually self_mem_nhdsWithin
  refine iid_concentrate hX (fun n o => weight K O.dstar (bwSeq c n) k o.D)
    (fun n => (wt_meas hk _ _ _).comp measurable_fst) (fun n => B / bwSeq c n) ?_ ?_ _ ?_
  · filter_upwards [hp] with n hn using fun o => hB _ _ _ hn
  · have lim := ((tendsto_rpow_neg_atTop (show 0 < (3/5 : ℝ) by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((B/c)^2)
    rw [mul_zero] at lim
    refine lim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    simp only [Function.comp_apply, bwSeq, Real.rpow_neg hn'.le]
    rw [show (3/5 : ℝ) = 1 - (1/5 : ℝ)*(↑(2:ℕ):ℝ) by norm_num, Real.rpow_sub hn',
      Real.rpow_one, Real.rpow_mul_natCast hn'.le (1/5 : ℝ) 2]
    field_simp
  · have lim := moment hk hc he hf (hl _).1 k (fun _ _ => 1) (fun _ => measurable_const)
      ⟨1, Eventually.of_forall fun _ _ _ => by simp⟩ 1 (fun _ _ => tendsto_const_nhds)
    rw [mul_one] at lim
    refine lim.congr' ?_
    filter_upwards [hp] with n hn
    have hi : Integrable (fun o : Obs q => weight K O.dstar (bwSeq c n) k o.D) O.law := by
      exact (integrable_const (B / bwSeq c n)).mono'
        ((wt_meas hk _ _ _).comp measurable_fst).aestronglyMeasurable
        (Eventually.of_forall fun o => by rw [Real.norm_eq_abs]; exact hB _ _ _ hn)
    rw [Design.law, Measure.integral_compProd hi]
    simp [Obs.D]

private abbrev Mark (q : ℕ) := ℝ × Vec q × Vec q × ℝ

private theorem mean_weighted (hk : Assumption8 K) (hc : 0 < c) (he : 0 < ε)
    (hf : O.Assumption7c ε) (hl : O.MeanLimits) (k : ℕ) (f : ℕ → Mark q → ℝ)
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n d, d ∈ Dplus O.dstar ε → Integrable (f n) (O.obs d))
    (hb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dplus O.dstar ε, O.condE (fun y => |f n y|) d ≤ N)
    (L : ℝ) (ht : ∀ u > 0, Tendsto (fun n => O.condE (f n) (O.dstar + bwSeq c n * u)) atTop (𝓝 L)) :
    (∀ᶠ n in atTop, Integrable (fun o : Obs q => weight K O.dstar (bwSeq c n) k o.D * f n o.2) O.law) ∧
    Tendsto (fun n => ∫ o : Obs q, weight K O.dstar (bwSeq c n) k o.D * f n o.2 ∂O.law)
      atTop (𝓝 (O.fSide Side.plus * kgam K Side.plus k 1 * L)) := by
  let := lawD_prob O
  obtain ⟨B,hB⟩ := wt_bound hk k
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  obtain ⟨N,hN⟩ := hb
  let w := fun n => weight K O.dstar (bwSeq c n) k
  have hi' : ∀ᶠ n in atTop, Integrable (fun o : Obs q => w n o.D * f n o.2) O.law := by
    have hh := bandwidth hc
    have hp : ∀ᶠ n in atTop, 0 < bwSeq c n := hh.eventually self_mem_nhdsWithin
    have hs := (show Tendsto (fun n => bwSeq c n * R) atTop (𝓝 0) by
      simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const R).eventually (gt_mem_nhds he)
    filter_upwards [hp,hs,hN] with n hn hs' hN'
    have hmeas : Measurable (fun o : Obs q => w n o.D * f n o.2) :=
      ((wt_meas hk _ _ _).comp measurable_fst).mul ((hm n).comp measurable_snd)
    have hevent : ∀ᵐ d ∂O.lawD, w n d = 0 ∨ d ∈ Dplus O.dstar ε := by
      have hne : ∀ᵐ d ∂O.lawD, d ≠ O.dstar := by unfold Design.lawD; exact Measure.ae_ne _ _
      filter_upwards [hne] with d hd
      rcases lt_or_gt_of_ne hd with hlt | hgt
      · left; simp [w, weight, hlt.not_ge]
      by_cases h : d < O.dstar + ε
      · exact Or.inr ⟨hgt,h⟩
      have hr : R < |d - O.dstar| / bwSeq c n := by
        rw [lt_div_iff₀ hn, abs_of_pos (sub_pos.mpr hgt)]; change bwSeq c n * R < ε at hs'; nlinarith
      left; simp [w, weight, hR _ (hr.trans_le (le_abs_self _))]
    apply (Measure.integrable_compProd_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hevent] with d hd
      change Integrable (fun y => w n d * f n y) _
      rcases hd with hw | hmem
      · simp [hw]
      · exact (hi n d hmem).const_mul _
    · refine (integrable_const (B / bwSeq c n * |N|)).mono'
        (hmeas.stronglyMeasurable.norm.integral_kernel_prod_right').aestronglyMeasurable ?_
      filter_upwards [hevent] with d hd
      change ‖∫ y, ‖w n d * f n y‖ ∂O.obs d‖ ≤ _
      have hb' := hB O.dstar _ d hn
      change |w n d| ≤ _ at hb'
      simp only [Real.norm_eq_abs, abs_mul, integral_const_mul, abs_abs]
      rcases hd with hw | hmem
      · rw [hw, abs_zero, zero_mul]; exact mul_nonneg ((abs_nonneg _).trans hb') (abs_nonneg _)
      · rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
        exact mul_le_mul hb' ((hN' _ hmem).trans (le_abs_self _))
          (integral_nonneg fun _ => abs_nonneg _) ((abs_nonneg _).trans hb')
  refine ⟨hi', ?_⟩
  have hN'' : ∀ᶠ n in atTop, ∀ d ∈ Dplus O.dstar ε, |O.condE (f n) d| ≤ N := by
    filter_upwards [hN] with n hn d hd
    exact (abs_integral_le_integral_abs).trans (hn d hd)
  refine (moment hk hc he hf (hl _).1 k (fun n => O.condE (f n))
    (fun n => (hm n).stronglyMeasurable.integral_kernel.measurable) ⟨N,hN''⟩ L ht).congr' ?_
  filter_upwards [hi'] with n hn
  rw [Design.law, Measure.integral_compProd hn]
  simp only [Obs.D, integral_const_mul, Design.condE, w]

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
private theorem weighted (hX : IsIIDSample P X O) (hk : Assumption8 K) (hc : 0 < c)
    (he : 0 < ε) (hf : O.Assumption7c ε) (hl : O.MeanLimits) (k : ℕ)
    (f : Mark q → ℝ) (hm : Measurable f)
    (hi : ∀ d ∈ Dnbhd O.dstar ε, Integrable f (O.obs d))
    (hui : O.UIOn f (Dnbhd O.dstar ε))
    (hlim : HasSideLim Side.plus (fun t => O.condE f (O.dstar+t))) :
    ConvInProb P (fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      weight K O.dstar (bwSeq c n) k (X i ω).D * f (X i ω).2)
      (O.fSide Side.plus * kgam K Side.plus k 1 * sideLim Side.plus (fun t => O.condE f (O.dstar+t))) := by
  let H := fun n => (bwSeq c n)⁻¹
  let E := fun n => {y | H n < |f y|}
  let g := fun n => (E n)ᶜ.indicator f
  let t := fun n => (E n).indicator (fun y => |f y|)
  have hE (n) : MeasurableSet (E n) := measurableSet_lt measurable_const hm.abs
  have hgm (n) : Measurable (g n) := hm.indicator (hE n).compl
  have htm (n) : Measurable (t n) := hm.abs.indicator (hE n)
  have hgi (n) (d) (hd : d ∈ Dplus O.dstar ε) : Integrable (g n) (O.obs d) :=
    (hi d (Or.inr hd)).indicator (hE n).compl
  have hti (n) (d) (hd : d ∈ Dplus O.dstar ε) : Integrable (t n) (O.obs d) :=
    (hi d (Or.inr hd)).abs.indicator (hE n)
  have htpos (n y) : 0 ≤ t n y := by unfold t; exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  have herr (n y) : |f y - g n y| = t n y := by
    by_cases hy : y ∈ E n <;> simp [g,t,hy]
  have hH : Tendsto H atTop atTop := (bandwidth hc).inv_tendsto_nhdsGT_zero
  have ht0 : ∀ η > 0, ∀ᶠ n in atTop, ∀ d ∈ Dplus O.dstar ε, O.condE (t n) d < η := by
    intro η hη
    obtain ⟨M,hM⟩ := hui η hη
    filter_upwards [hH.eventually (eventually_ge_atTop M)] with n hn d hd
    unfold Design.condE t
    rw [integral_indicator (hE n)]
    refine lt_of_le_of_lt ?_ (hM d (Or.inr hd))
    exact setIntegral_mono_set (hi d (Or.inr hd)).abs.integrableOn
      (Eventually.of_forall fun y => abs_nonneg _) (Eventually.of_forall fun y hy => hn.trans_lt hy)
  have htu (u : ℝ) (hu : 0 < u) : Tendsto (fun n => bwSeq c n * u) atTop (𝓝[>] (0:ℝ)) := by
    have hh := bandwidth hc
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const u, ?_⟩
    filter_upwards [hh.eventually self_mem_nhdsWithin] with n hn using mul_pos hn hu
  have hev (u : ℝ) (hu : 0 < u) : ∀ᶠ n in atTop, O.dstar + bwSeq c n * u ∈ Dplus O.dstar ε := by
    filter_upwards [(htu u hu).eventually (Ioo_mem_nhdsGT he)] with n hn
    exact ⟨lt_add_of_pos_right _ hn.1, add_lt_add_right hn.2 _⟩
  have htl (u : ℝ) (hu : 0 < u) : Tendsto (fun n => O.condE (t n) (O.dstar + bwSeq c n*u)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hev u hu,ht0 η hη] with n hd hn
    rw [Real.dist_eq, sub_zero, Design.condE, abs_of_nonneg (integral_nonneg (f := t n) (htpos n))]
    exact hn _ hd
  have htb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dplus O.dstar ε, O.condE (fun y => |t n y|) d ≤ N := by
    refine ⟨1, ?_⟩
    filter_upwards [ht0 1 one_pos] with n hn d hd
    simp only [abs_of_nonneg (htpos n _)]
    exact (hn d hd).le
  have hgb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dplus O.dstar ε, O.condE (fun y => |g n y|) d ≤ N := by
    obtain ⟨M,hM⟩ := hui 1 one_pos
    let S := {y | M < |f y|}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hm.abs
    refine ⟨|M|+1, Eventually.of_forall fun n d hd => ?_⟩
    have hi' := (hi d (Or.inr hd)).abs.indicator hS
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
      simpa using add_le_add_right (hM d (Or.inr hd)).le |M|
  let L := sideLim Side.plus (fun t => O.condE f (O.dstar + t))
  have hgl (u : ℝ) (hu : 0 < u) : Tendsto (fun n => O.condE (g n) (O.dstar + bwSeq c n*u)) atTop (𝓝 L) := by
    have hfl : Tendsto (fun t => O.condE f (O.dstar+t)) (𝓝[>] 0) (𝓝 L) := by
      obtain ⟨l,hll⟩ := hlim
      change Tendsto _ (𝓝[>] 0) _ at hll
      simpa only [L, sideLim, sideFilter, hll.limUnder_eq] using hll
    have hfl' := hfl.comp (htu u hu)
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hev u hu,ht0 (η/2) (half_pos hη), Metric.tendsto_nhds.mp hfl' _ (half_pos hη)] with n hd hn hl'
    let d := O.dstar + bwSeq c n * u
    have hdist : dist (O.condE f d) (O.condE (g n) d) < η/2 := by
      rw [Real.dist_eq, Design.condE, Design.condE, ← integral_sub (hi d (Or.inr hd)) (hgi n d hd)]
      apply lt_of_le_of_lt abs_integral_le_integral_abs
      simp only [herr]; exact hn _ hd
    rw [dist_comm] at hdist
    exact lt_of_le_of_lt (dist_triangle _ (O.condE f d) _) (by simpa using add_lt_add hdist hl')
  let w := fun n => weight K O.dstar (bwSeq c n) k
  have hp : ∀ᶠ n in atTop, 0 < bwSeq c n := (bandwidth hc).eventually self_mem_nhdsWithin
  have hwe : ∀ᶠ n in atTop, (fun o : Obs q => |w n o.D * f o.2 - w n o.D * g n o.2|) =
      (fun o : Obs q => w n o.D * t n o.2) := by
    filter_upwards [hp] with n hn
    funext o
    rw [← mul_sub, abs_mul, herr, abs_of_nonneg]
    by_cases hd : O.dstar ≤ o.D
    · have hnn := sub_nonneg.mpr hd
      unfold w weight; rw [if_pos hd]
      exact mul_nonneg (mul_nonneg (by positivity) (hk.1 _)) (by positivity)
    · simp [w,weight,hd]
  obtain ⟨hit,htt⟩ := mean_weighted hk hc he hf hl k t htm hti htb 0 htl
  rw [mul_zero] at htt
  refine perturb hX (fun n o => w n o.D * f o.2) (fun n o => w n o.D * g n o.2)
    (O.fSide Side.plus * kgam K Side.plus k 1 * L) ?_ ?_ ?_
  · obtain ⟨B,hB⟩ := wt_bound hk k
    refine iid_concentrate hX (fun n o => w n o.D * g n o.2) (fun n => ((wt_meas hk _ _ _).comp measurable_fst).mul
      ((hgm n).comp measurable_snd)) (fun n => B / bwSeq c n * H n) ?_ ?_ _
      (mean_weighted hk hc he hf hl k g hgm hgi hgb L hgl).2
    · filter_upwards [hp] with n hn o
      have hle : |g n o.2| ≤ H n := by
        by_cases hy : o.2 ∈ E n
        · simpa [g,hy,H] using (inv_nonneg.mpr hn.le)
        · simpa [g,hy] using (le_of_not_gt hy : |f o.2| ≤ H n)
      rw [abs_mul]
      exact mul_le_mul (hB _ _ _ hn) hle (abs_nonneg _) ((abs_nonneg _).trans (hB O.dstar _ o.D hn))
    · have lim := ((tendsto_rpow_neg_atTop (show 0 < (1/5 : ℝ) by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((B/c^2)^2)
      rw [mul_zero] at lim
      refine lim.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
      have hpow : ((n:ℝ)^(1/5:ℝ))^5 = (n:ℝ) := by
        rw [← Real.rpow_mul_natCast hn'.le]; norm_num
      simp only [Function.comp_apply, H, bwSeq, Real.rpow_neg hn'.le]
      field_simp
      rw [hpow]
  · filter_upwards [hwe,hit] with n hn hi'
    rw [hn]; exact hi'
  · refine htt.congr' ?_
    filter_upwards [hwe] with n hn
    rw [hn]

theorem solution {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hui : O.DesignUI ε) :
    ConvInProbMat P (fun n ω => (tuningAt K O.dstar ch cb n).PsiHat2 Side.plus (path X ω) n) (O.Psi2 K Side.plus) := by
  intro i j
  have r (T : Tuning) (o : Obs q) (a : Fin 3) : T.R2 o a = ((o.D - T.dstar) / T.b) ^ a.val := by
    fin_cases a <;> simp [Tuning.R2]
  rcases i with i | i <;> rcases j with j | j
  · have ht := scalar hc.sample hc.a8 hc.cb_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits (i.val+j.val)
    simpa only [Tuning.PsiHat2, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, vecMulVec_apply, Design.Psi2, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Sum.elim_inl, r, pow_add,
      Tuning.wt, Tuning.sideInd, tuningAt, path, weight, mul_assoc] using! ht
  · have ht := weighted hc.sample hc.a8 hc.cb_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits i.val
      (fun y => y.2.1 j) (by fun_prop) (fun d hd => (hc.meansIntegrable d hd).2.1 j)
      (hui.2.1 j) ((hc.meanLimits _).2.2.1 j)
    simpa only [Tuning.PsiHat2, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, vecMulVec_apply, Design.Psi2, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr, r,
      Tuning.wt, Tuning.sideInd, tuningAt, path, weight, mul_assoc] using! ht
  · have ht := weighted hc.sample hc.a8 hc.cb_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits j.val
      (fun y => y.2.2.1 i) (by fun_prop) (fun d hd => (hc.meansIntegrable d hd).2.2.1 i)
      (hui.2.2.1 i) ((hc.meanLimits _).2.2.2.1 i)
    simpa only [Tuning.PsiHat2, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, vecMulVec_apply, Design.Psi2, Matrix.fromBlocks_apply₂₁, Sum.elim_inl, Sum.elim_inr, r, Obs.Z, Design.muZ0, Design.muZ, mul_comm, mul_left_comm,
      Tuning.wt, Tuning.sideInd, tuningAt, path, weight, mul_assoc] using! ht
  · have ht := weighted hc.sample hc.a8 hc.cb_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits 0
      (fun y => y.2.2.1 i * y.2.1 j) (by fun_prop) (fun d hd => (hc.meansIntegrable d hd).2.2.2.1 i j)
      (hui.2.2.2.1 i j) ((hc.meanLimits _).2.2.2.2.1 i j)
    simpa only [Tuning.PsiHat2, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, vecMulVec_apply, Design.Psi2, Matrix.fromBlocks_apply₂₂, Sum.elim_inr, pow_zero, mul_one,
      Tuning.wt, Tuning.sideInd, tuningAt, path, weight, mul_assoc] using! ht
