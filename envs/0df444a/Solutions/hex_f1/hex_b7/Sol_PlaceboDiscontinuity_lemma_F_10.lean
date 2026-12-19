-- Prove2me | solution 1 for PlaceboDiscontinuity.lemma_F_10
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:53:04.263903+00:00
-- url     : https://prove2.me/submissions/172c031a-2060-4741-9f9e-ca06281b0cdd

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

private theorem atWeight (hX : IsIIDSample P X O) (hk : Assumption8 K) (hc : 0 < c)
    {p : ℝ → Prop} (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), p t) (k : ℕ) :
    ∀ᶠ z in probable P, ∀ i, weight K O.dstar (bwSeq c z.1) k (X i z.2).D = 0 ∨
      p ((X i z.2).D - O.dstar) := by
  obtain ⟨r,hr,hpr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  have hh := (bandwidth hc).comp (highN (P := P))
  have hs := (show Tendsto (fun z : ℕ × Ω => bwSeq c z.1 * R) (probable P) (𝓝 0) by
    simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const R).eventually (gt_mem_nhds hr)
  filter_upwards [hh.eventually self_mem_nhdsWithin, hs, noCut hX] with z hz hs' hne i
  change 0 < bwSeq c z.1 at hz
  change bwSeq c z.1 * R < r at hs'
  rcases lt_or_gt_of_ne (hne i) with h | h
  · left; simp [weight,h.not_ge]
  by_cases h' : (X i z.2).D - O.dstar < r
  · exact Or.inr (hpr ⟨sub_pos.mpr h,h'⟩)
  have hr' : R < |(X i z.2).D - O.dstar| / bwSeq c z.1 := by
    rw [lt_div_iff₀ hz, abs_of_pos (sub_pos.mpr h)]; nlinarith
  left; simp [weight,hR _ (hr'.trans_le (le_abs_self _))]

private theorem localMoment (hX : IsIIDSample P X O) (hk : Assumption8 K) (hc : 0 < c)
    (he : 0 < ε) (hf : O.Assumption7c ε) (hl : O.MeanLimits) (k : ℕ)
    {f : ℝ → ℝ} {a : ℝ} (ha : Tendsto f (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun z : ℕ × Ω => (z.1:ℝ)⁻¹ * ∑ i ∈ Finset.range z.1,
      weight K O.dstar (bwSeq c z.1) k (X i z.2).D * f ((X i z.2).D - O.dstar))
      (probable P) (𝓝 (O.fSide Side.plus * kgam K Side.plus k 1 * a)) := by
  let w := fun (z : ℕ × Ω) i => weight K O.dstar (bwSeq c z.1) k (X i z.2).D
  let S := fun z : ℕ × Ω => (z.1:ℝ)⁻¹ * ∑ i ∈ Finset.range z.1, w z i
  let L := O.fSide Side.plus * kgam K Side.plus k 1
  have hS := cp.mp (scalar hX hk hc he hf hl k)
  change Tendsto S (probable P) (𝓝 L) at hS
  have hb := hS.eventually (gt_mem_nhds (show L < |L|+1 by linarith [le_abs_self L]))
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let η := (δ/2) / (|L| + 1)
  have hη : 0 < η := by unfold η; positivity
  have hnear := atWeight hX hk hc (Metric.tendsto_nhds.mp ha η hη) k
  filter_upwards [hb,hnear,Metric.tendsto_nhds.mp (hS.mul_const a) _ (half_pos hδ),
    highN.eventually ((bandwidth hc).eventually self_mem_nhdsWithin)] with z hz hn hs hp
  refine lt_of_le_of_lt (dist_triangle _ (S z * a) _) (lt_of_lt_of_eq
    (add_lt_add ?_ hs) (add_halves δ))
  rw [Real.dist_eq]
  have hbound : S z * η < δ/2 := by
    refine lt_of_lt_of_eq (mul_lt_mul_of_pos_right hz hη) ?_
    unfold η; field_simp
  refine lt_of_le_of_lt ?_ hbound
  unfold S
  rw [mul_assoc, mul_assoc, Finset.sum_mul, Finset.sum_mul, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (z.1:ℝ)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  change |w z i * f _ - w z i * a| ≤ w z i * η
  rw [← mul_sub, abs_mul]
  change 0 < bwSeq c z.1 at hp
  have hw : 0 ≤ w z i := by
    by_cases hd : O.dstar ≤ (X i z.2).D
    · have hnn := sub_nonneg.mpr hd
      unfold w weight; rw [if_pos hd]
      exact mul_nonneg (mul_nonneg (by positivity) (hk.1 _)) (by positivity)
    · simp [w,weight,hd]
  rw [abs_of_nonneg hw]
  rcases hn i with hi | hi
  · simp [w,hi]
  · rw [Real.dist_eq] at hi
    exact mul_le_mul_of_nonneg_left hi.le hw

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

private theorem fitId {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (w y r : ℕ → ℝ) (u v : ℕ → ι → ℝ) (β : ι → ℝ) (h : ℝ)
    (A : Matrix ι ι ℝ) (heq : A = Tuning.avg n (fun i => w i • vecMulVec (u i) (v i)))
    (hi : IsUnit A.det) :
    (h^2)⁻¹ • (A⁻¹ *ᵥ Tuning.avg n (fun i => (w i * y i) • u i) - β -
      A⁻¹ *ᵥ Tuning.avg n (fun i => (w i * r i) • u i)) =
    A⁻¹ *ᵥ Tuning.avg n (fun i => (w i * ((y i - v i ⬝ᵥ β - r i) / h^2)) • u i) := by
  have hc : A⁻¹ *ᵥ (A *ᵥ β) = β := by rw [mulVec_mulVec, nonsing_inv_mul _ hi, one_mulVec]
  conv_lhs => enter [2,1,2]; rw [← hc]
  rw [← mulVec_sub, ← mulVec_sub, ← mulVec_smul]
  congr 1
  rw [heq, Tuning.avg, Tuning.avg, Tuning.avg, Tuning.avg, smul_mulVec, sum_mulVec,
    ← smul_sub, ← smul_sub, smul_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mulVec, vecMulVec_mulVec]
  ext j
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, op_smul_eq_mul]
  ring

private theorem scaleC (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    Real.sqrt (n * bwSeq c n) * bwSeq c n ^ 2 = constC c := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < bwSeq c n := by unfold bwSeq; positivity
  have hpow : bwSeq c n ^ 5 = c ^ 5 / n := by
    rw [bwSeq, mul_pow, ← Real.rpow_mul_natCast hn'.le]
    norm_num [div_eq_mul_inv, Real.rpow_neg hn'.le]
  have hC : 0 < constC c := by unfold constC; positivity
  apply (sq_eq_sq₀ (by positivity) hC.le).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), constC, ← Real.rpow_mul_natCast hc.le]
  norm_num
  rw [show (n:ℝ)*bwSeq c n * (bwSeq c n ^ 2)^2 = n * bwSeq c n ^ 5 by ring, hpow]
  field_simp

private theorem linBias (hX : IsIIDSample P X O) (hk : Assumption8 K) (hc : 0 < c)
    (he : 0 < ε) (hf : O.Assumption7c ε) (hl : O.MeanLimits) (k : ℕ)
    {f : ℝ → ℝ} (hd : ContDiffOn ℝ 3 f (Ioo 0 ε))
    (hb : ∀ m ≤ 2, HasSideLim Side.plus (iteratedDeriv m f)) :
    Tendsto (fun z : ℕ × Ω => (z.1:ℝ)⁻¹ * ∑ i ∈ Finset.range z.1,
      weight K O.dstar (bwSeq c z.1) k (X i z.2).D *
        ((f ((X i z.2).D-O.dstar) - gDer Side.plus f 0 -
          ((X i z.2).D-O.dstar)*gDer Side.plus f 1) / (bwSeq c z.1)^2))
      (probable P) (𝓝 (O.fSide Side.plus * kgam K Side.plus (k+2) 1 * (gDer Side.plus f 2 / 2))) := by
  refine (localMoment hX hk hc he hf hl (k+2) (taylorRight he hd hb)).congr' ?_
  filter_upwards [noCut hX] with z hz
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have ht := sub_ne_zero.mpr (hz i)
  rw [weight, weight, pow_add, div_pow _ _ 2]
  field_simp

set_option maxHeartbeats 800000 in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hinv : IsUnit (O.Gamma1 K Side.plus).det ∧ IsUnit (O.Gamma2 K Side.plus).det) (j : Fin q) :
    ConvInProbVec P (fun n ω =>
        ((tuningAt K O.dstar ch cb n).GammaHat1 Side.plus (path X ω) n)⁻¹ *ᵥ
            (Real.sqrt (n * (bwSeq ch n)) • (tuningAt K O.dstar ch cb n).etaHatW Side.plus (path X ω) n j) -
          (Real.sqrt (n * (bwSeq ch n)) * (bwSeq ch n) ^ 2 *
              (((tuningAt K O.dstar ch cb n).GammaHat2 Side.plus (path X ω) n)⁻¹ *ᵥ
                (((n : ℝ) * (bwSeq cb n) ^ 2)⁻¹ • ∑ i ∈ Finset.range n,
                  ((tuningAt K O.dstar ch cb n).wt Side.plus (bwSeq cb n) (X i ω) * O.residW j (X i ω)) • (tuningAt K O.dstar ch cb n).R2 (X i ω))) 2) •
            (((tuningAt K O.dstar ch cb n).GammaHat1 Side.plus (path X ω) n)⁻¹ *ᵥ (tuningAt K O.dstar ch cb n).LambdaHat Side.plus (path X ω) n) -
          (O.Gamma1 K Side.plus)⁻¹ *ᵥ O.etaW K ch Side.plus j)
      (fun _ => 0) := by
  have hG1 : Tendsto (fun z : ℕ × Ω => (tuningAt K O.dstar ch cb z.1).GammaHat1 Side.plus (path X z.2) z.1)
      (probable P) (𝓝 (O.Gamma1 K Side.plus)) := by
    refine matLim (G := fun n ω => (tuningAt K O.dstar ch cb n).GammaHat1 Side.plus (path X ω) n) ?_
    intro i b
    have ht := scalar hc.sample hc.a8 hc.ch_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits (i.val+b.val)
    have r (T : Tuning) (o : Obs q) (a : Fin 2) : T.R1 o a = ((o.D - T.dstar) / T.h) ^ a.val := by
      fin_cases a <;> simp [Tuning.R1]
    simpa only [Tuning.GammaHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, vecMulVec_apply, r, Design.Gamma1, Matrix.of_apply, Tuning.wt,
      Tuning.sideInd, tuningAt, path, weight, mul_assoc, pow_add] using! ht
  have hG2 : Tendsto (fun z : ℕ × Ω => (tuningAt K O.dstar ch cb z.1).GammaHat2 Side.plus (path X z.2) z.1)
      (probable P) (𝓝 (O.Gamma2 K Side.plus)) := by
    refine matLim (G := fun n ω => (tuningAt K O.dstar ch cb n).GammaHat2 Side.plus (path X ω) n) ?_
    intro i b
    have ht := scalar hc.sample hc.a8 hc.cb_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits (i.val+b.val)
    have r (T : Tuning) (o : Obs q) (a : Fin 3) : T.R2 o a = ((o.D - T.dstar) / T.b) ^ a.val := by
      fin_cases a <;> simp [Tuning.R2]
    simpa only [Tuning.GammaHat2, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul, vecMulVec_apply, r, Design.Gamma2, Matrix.of_apply, Tuning.wt,
      Tuning.sideInd, tuningAt, path, weight, mul_assoc, pow_add] using! ht
  have hΛ : Tendsto (fun z : ℕ × Ω => (tuningAt K O.dstar ch cb z.1).LambdaHat Side.plus (path X z.2) z.1)
      (probable P) (𝓝 (O.Lambda K Side.plus)) := by
    have hv : ConvInProbVec P (fun n ω => (tuningAt K O.dstar ch cb n).LambdaHat Side.plus (path X ω) n) (O.Lambda K Side.plus) := by
      intro i
      have ht := scalar hc.sample hc.a8 hc.ch_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits (2+i.val)
      have r (T : Tuning) (o : Obs q) (a : Fin 2) : T.R1 o a = ((o.D - T.dstar) / T.h) ^ a.val := by
        fin_cases a <;> simp [Tuning.R1]
      have l : O.Lambda K Side.plus i = O.fSide Side.plus * kgam K Side.plus (2+i.val) 1 := by
        fin_cases i <;> rfl
      simpa only [Tuning.LambdaHat, Tuning.avg, Pi.smul_apply, Finset.sum_apply, l,
        smul_eq_mul, r, Tuning.wt, Tuning.sideInd, tuningAt, path, weight, mul_assoc, pow_add] using! ht
    refine tendsto_pi_nhds.mpr fun a => ?_
    have h := cp.mp (hv a)
    exact h
  let T := tuningAt K O.dstar ch cb
  let A := fun z : ℕ × Ω => (T z.1).GammaHat2 Side.plus (path X z.2) z.1
  let u := fun (z : ℕ × Ω) i => (T z.1).R2 (X i z.2)
  let w := fun (z : ℕ × Ω) i => (T z.1).wt Side.plus (bwSeq cb z.1) (X i z.2)
  let f := O.muW j
  let β := fun n => ![gDer Side.plus f 0, bwSeq cb n * gDer Side.plus f 1, 0]
  let y := fun (z : ℕ × Ω) i => (X i z.2).W j
  let r := fun (z : ℕ × Ω) i => O.residW j (X i z.2)
  let B := fun z : ℕ × Ω => Tuning.avg z.1 (fun i =>
    (w z i * ((y z i - u z i ⬝ᵥ β z.1 - r z i) / (bwSeq cb z.1)^2)) • u z i)
  let b : Fin 3 → ℝ := Pi.single (2 : Fin 3) (O.muWDer Side.plus j 2 / 2)
  have hb : Tendsto B (probable P) (𝓝 (O.Gamma2 K Side.plus *ᵥ b)) := by
    refine tendsto_pi_nhds.mpr fun a => ?_
    have h := linBias hc.sample hc.a8 hc.cb_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits a.val
      (hc.a7.1.2.1 j).1 ((hc.biasLimits.1 _).2 j)
    have heq : (O.Gamma2 K Side.plus *ᵥ b) a =
        O.fSide Side.plus * kgam K Side.plus (a.val+2) 1 * (gDer Side.plus f 2 / 2) := by
      unfold b
      rw [mulVec_single]
      rfl
    rw [heq]
    refine h.congr' ?_
    filter_upwards [highN.eventually ((bandwidth hc.cb_pos).eventually self_mem_nhdsWithin)] with z hz
    change 0 < bwSeq cb z.1 at hz
    simp only [B, Tuning.avg, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hd : u z i ⬝ᵥ β z.1 = gDer Side.plus f 0 + ((X i z.2).D - O.dstar) * gDer Side.plus f 1 := by
      simp [u, T, tuningAt, Tuning.R2, β, dotProduct, Fin.sum_univ_three]; field_simp
    have hu : u z i a = (((X i z.2).D - O.dstar) / bwSeq cb z.1)^a.val := by
      fin_cases a <;> simp [u, T, tuningAt, Tuning.R2]
    rw [hd,hu]
    rw [show weight K O.dstar (bwSeq cb z.1) a.val (X i z.2).D =
      w z i * (((X i z.2).D - O.dstar) / bwSeq cb z.1)^a.val from rfl]
    unfold y r f
    simp only [Design.residW]
    ring
  have hV := invLim hG2 hinv.2 hb
  rw [mulVec_mulVec, nonsing_inv_mul _ hinv.2, one_mulVec] at hV
  have hV2 := tendsto_pi_nhds.mp hV 2
  have hb2 : b 2 = O.muWDer Side.plus j 2 / 2 := by simp [b]
  rw [hb2] at hV2
  have hU := invLim hG1 hinv.1 hΛ
  intro a
  have hs := (hV2.const_mul (constC ch)).mul (tendsto_pi_nhds.mp hU a)
  have he : constC ch * (O.muWDer Side.plus j 2 / 2) *
      ((O.Gamma1 K Side.plus)⁻¹ *ᵥ O.Lambda K Side.plus) a =
      ((O.Gamma1 K Side.plus)⁻¹ *ᵥ O.etaW K ch Side.plus j) a := by
    simp only [Design.etaW, mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [he] at hs
  have hs' := hs.sub_const (((O.Gamma1 K Side.plus)⁻¹ *ᵥ O.etaW K ch Side.plus j) a)
  rw [sub_self] at hs'
  apply cp.mpr
  refine hs'.congr' ?_
  have hunit := (continuous_id.matrix_det.continuousAt.tendsto.comp hG2).eventually
    (isOpen_ne.mem_nhds hinv.2.ne_zero)
  filter_upwards [hunit, highN.eventually (eventually_gt_atTop 0)] with z hz hn
  change 0 < z.1 at hn
  have ha : IsUnit (A z).det := isUnit_iff_ne_zero.mpr hz
  have hid := fitId z.1 (w z) (y z) (r z) (u z) (u z) (β z.1) (bwSeq cb z.1) (A z) rfl ha
  have h0 : β z.1 2 = 0 := rfl
  let U := ((T z.1).GammaHat1 Side.plus (path X z.2) z.1)⁻¹ *ᵥ
    (T z.1).LambdaHat Side.plus (path X z.2) z.1
  change constC ch * ((A z)⁻¹ *ᵥ B z) 2 * U a - _ = _
  unfold B
  rw [← hid, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.sub_apply, h0, ← scaleC hc.ch_pos z.1 hn]
  simp only [Tuning.etaHatW, Tuning.mu2Hat, Tuning.kappaHat, Tuning.avg, mulVec_smul,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, U, A, T, w, y, u, r, path, tuningAt, _root_.mul_inv_rev]
  ring
