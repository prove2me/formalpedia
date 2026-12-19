-- Prove2me | solution 1 for IncentInfoAcq.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:38:15.922914+00:00
-- url     : https://prove2.me/submissions/c13341d7-8496-4fed-9d4b-e2819a0709e0

import Theorems.hex_82.hex_e1.Thm_IncentInfoAcq_lemma_9
import Theorems.hex_c1.hex_74.Thm_IncentInfoAcq_cutoff_truthful
import Theorems.hex_66.hex_f1.Thm_IncentInfoAcq_cutoff_expected_concave
import Theorems.hex_e0.hex_c1.Thm_IncentInfoAcq_affine_perturbation
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity
open IncentInfoAcq MeasureTheory Set Filter Topology
private lemma cdf_deriv (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (x : ℝ) :
    HasDerivAt (cdf ϕ) (ϕ x) x := by
  have hc := hϕ.1.continuous
  have hi := hϕ.2.2.1
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (cdf ϕ 0)
  apply h.congr_of_eventuallyEq
  filter_upwards with y
  rw [← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
  exact (sub_add_cancel _ _).symm
private lemma cutoff_admissible (d : ℝ) : IsAdmissible (cutoff d) := by
  refine ⟨?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const measurable_const
  · intro x
    unfold cutoff
    split_ifs <;> norm_num
  · apply HasCompactSupport.is_zero_at_infty
    refine HasCompactSupport.intro (K := Icc (-|d|) |d|) isCompact_Icc ?_
    intro x hx
    unfold cutoff
    rw [if_neg]
    intro h
    apply hx
    rw [mem_Icc, ← abs_le]
    exact h.trans (le_abs_self d)
private lemma precision_at {F c : ℝ → ℝ} {l : ℝ}
    (h : IsGreatest {μ | IsBestPrecision F c μ} l) :
    precisionOf F c = if 0 ≤ F l - c l then l else 0 := by
  classical
  unfold precisionOf
  split
  · rename_i he
    obtain ⟨hmax,hpay⟩ := Classical.choose_spec he
    have hle := hmax.unique h
    rw [hle] at hpay ⊢
    exact (if_pos hpay).symm
  · rename_i he
    exact (if_neg (fun hp => he ⟨l,h,hp⟩)).symm

private lemma precision_nonneg (F c : ℝ → ℝ) : 0 ≤ precisionOf F c := by
  unfold precisionOf
  split
  · rename_i h
    exact (Classical.choose_spec h).1.1.1
  · rfl

lemma DB_phi_abs {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (y : ℝ) : ϕ |y| = ϕ y := by
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, hϕ.2.2.2.2.1]

lemma DB_phi_le_of_abs_le {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {x y : ℝ} (h : |x| ≤ |y|) :
    ϕ y ≤ ϕ x := by
  rw [← DB_phi_abs hϕ x, ← DB_phi_abs hϕ y]
  exact hϕ.2.2.2.2.2 (abs_nonneg x) (abs_nonneg y) h

lemma DB_payoff_eq (ϕ : ℝ → ℝ) (lam : ℝ) (t : ℝ → ℝ) (b : ℝ) :
    reportPayoff ϕ lam t b = ∫ x, t (x - b) * (lam * ϕ (lam * x)) := by
  simp [reportPayoff, sigDens]

lemma DB_g_int {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {lam : ℝ} (hlam : lam ≠ 0) :
    Integrable (fun x => lam * ϕ (lam * x)) :=
  (hϕ.2.2.1.comp_mul_left' hlam).const_mul lam

lemma DB_g_integral {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, lam * ϕ (lam * x) = 1 := by
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => ϕ x) lam, hϕ.2.2.2.1, smul_eq_mul,
    mul_one, abs_of_pos (inv_pos.mpr hlam)]
  field_simp

lemma DB_tg_int {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {lam : ℝ} (hlam : lam ≠ 0) (b : ℝ) :
    Integrable (fun x => t (x - b) * (lam * ϕ (lam * x))) :=
  (DB_g_int hϕ hlam).bdd_mul (c := 1) ((ht.1.comp (measurable_id.sub_const b)).aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.2.1 (x - b)])

lemma DB_payoff_nonneg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {lam : ℝ} (hlam : 0 ≤ lam) (b : ℝ) : 0 ≤ reportPayoff ϕ lam t b := by
  rw [DB_payoff_eq]
  exact integral_nonneg fun x => mul_nonneg (ht.2.1 _).1 (mul_nonneg hlam (hϕ.2.1 _))

lemma DB_payoff_le_one {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {lam : ℝ} (hlam : 0 < lam) (b : ℝ) : reportPayoff ϕ lam t b ≤ 1 := by
  rw [DB_payoff_eq, ← DB_g_integral hϕ hlam]
  refine integral_mono (DB_tg_int hϕ ht hlam.ne' b) (DB_g_int hϕ hlam.ne') fun x => ?_
  have h1 := mul_nonneg hlam.le (hϕ.2.1 (lam * x))
  have h2 := ht.2.1 (x - b)
  simp only
  nlinarith

lemma DB_bdd {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {lam : ℝ} (hlam : 0 < lam) : BddAbove (range fun b => reportPayoff ϕ lam t b) :=
  ⟨1, by rintro _ ⟨b, rfl⟩; exact DB_payoff_le_one hϕ ht hlam b⟩

lemma DB_payoff_le_E {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {lam : ℝ} (hlam : 0 < lam) (b : ℝ) : reportPayoff ϕ lam t b ≤ E ϕ lam t := by
  unfold E
  rw [if_pos hlam]
  exact le_csSup (DB_bdd hϕ ht hlam) ⟨b, rfl⟩

lemma DB_E_le_of {ϕ : ℝ → ℝ} {t : ℝ → ℝ} {lam a : ℝ} (hlam : 0 < lam)
    (h : ∀ b, reportPayoff ϕ lam t b ≤ a) : E ϕ lam t ≤ a := by
  unfold E
  rw [if_pos hlam]
  exact csSup_le (range_nonempty _) (by rintro _ ⟨b, rfl⟩; exact h b)

lemma E_nonneg {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t) (lam : ℝ) :
    0 ≤ E ϕ lam t := by
  by_cases hlam : 0 < lam
  · exact (DB_payoff_nonneg hϕ ht hlam.le 0).trans (DB_payoff_le_E hϕ ht hlam 0)
  · unfold E; rw [if_neg hlam]

lemma E_le_one {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t) (lam : ℝ) :
    E ϕ lam t ≤ 1 := by
  by_cases hlam : 0 < lam
  · exact DB_E_le_of hlam (DB_payoff_le_one hϕ ht hlam)
  · unfold E; rw [if_neg hlam]; norm_num

/-- The `L¹` distance between the scaled densities. -/
noncomputable def DB_D (ϕ : ℝ → ℝ) (lam mu : ℝ) : ℝ :=
  ∫ x, |lam * ϕ (lam * x) - mu * ϕ (mu * x)|

lemma DB_payoff_sub_le {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (b : ℝ) :
    reportPayoff ϕ lam t b ≤ reportPayoff ϕ mu t b + DB_D ϕ lam mu := by
  rw [DB_payoff_eq, DB_payoff_eq]
  have hsub : (∫ x, t (x - b) * (lam * ϕ (lam * x))) - ∫ x, t (x - b) * (mu * ϕ (mu * x)) =
      ∫ x, t (x - b) * (lam * ϕ (lam * x) - mu * ϕ (mu * x)) := by
    rw [← integral_sub (DB_tg_int hϕ ht hlam.ne' b) (DB_tg_int hϕ ht hmu.ne' b)]
    congr 1; ext x; ring
  have hint : Integrable (fun x => |lam * ϕ (lam * x) - mu * ϕ (mu * x)|) :=
    ((DB_g_int hϕ hlam.ne').sub (DB_g_int hϕ hmu.ne')).abs
  have := norm_integral_le_of_norm_le (f := fun x => t (x - b) * (lam * ϕ (lam * x) - mu * ϕ (mu * x)))
    hint (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := ht.2.1 (x - b)
      have h2 : |t (x - b)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      exact (mul_le_of_le_one_left (abs_nonneg _) h2))
  rw [Real.norm_eq_abs] at this
  unfold DB_D
  linarith [le_abs_self (∫ x, t (x - b) * (lam * ϕ (lam * x) - mu * ϕ (mu * x)))]

lemma DB_D_symm (ϕ : ℝ → ℝ) (lam mu : ℝ) : DB_D ϕ lam mu = DB_D ϕ mu lam := by
  unfold DB_D; congr 1; ext x; exact abs_sub_comm _ _

lemma DB_E_dist {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    |E ϕ mu t - E ϕ lam t| ≤ DB_D ϕ lam mu := by
  have h1 : E ϕ lam t ≤ E ϕ mu t + DB_D ϕ lam mu :=
    DB_E_le_of hlam fun b => (DB_payoff_sub_le hϕ ht hlam hmu b).trans
      (by linarith [DB_payoff_le_E hϕ ht hmu b])
  have h2 : E ϕ mu t ≤ E ϕ lam t + DB_D ϕ lam mu := by
    rw [DB_D_symm]
    exact DB_E_le_of hmu fun b => (DB_payoff_sub_le hϕ ht hmu hlam b).trans
      (by linarith [DB_payoff_le_E hϕ ht hlam b])
  rw [abs_le]; constructor <;> linarith

lemma DB_D_tendsto {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun mu => DB_D ϕ lam mu) (𝓝 lam) (𝓝 0) := by
  have hc : Continuous ϕ := hϕ.1.continuous
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := 𝓝 lam)
    (F := fun mu x => |lam * ϕ (lam * x) - mu * ϕ (mu * x)|) (f := fun _ => (0:ℝ))
    (fun x => lam * ϕ (lam * x) + 2 * lam * ϕ (lam / 2 * x))
    (Eventually.of_forall fun mu => (by fun_prop : Continuous fun x =>
      |lam * ϕ (lam * x) - mu * ϕ (mu * x)|).aestronglyMeasurable)
    (by
      filter_upwards [Ioo_mem_nhds (by linarith : lam / 2 < lam) (by linarith : lam < 2 * lam)]
        with mu hmu
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_abs]
      have hmu0 : 0 < mu := by linarith [hmu.1]
      have a1 := mul_nonneg hlam.le (hϕ.2.1 (lam * x))
      have a2 := mul_nonneg hmu0.le (hϕ.2.1 (mu * x))
      have hph : ϕ (mu * x) ≤ ϕ (lam / 2 * x) := by
        apply DB_phi_le_of_abs_le hϕ
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < lam / 2), abs_of_pos hmu0]
        exact mul_le_mul_of_nonneg_right hmu.1.le (abs_nonneg x)
      have a3 : mu * ϕ (mu * x) ≤ 2 * lam * ϕ (lam / 2 * x) :=
        mul_le_mul (by linarith [hmu.2]) hph (hϕ.2.1 _) (by linarith)
      rw [abs_le]; constructor <;> linarith)
    ((DB_g_int hϕ hlam.ne').add (by
      have := (DB_g_int hϕ (by positivity : lam / 2 ≠ 0)).const_mul 4
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only; ring))
    (Eventually.of_forall fun x => by
      have : Continuous fun mu => |lam * ϕ (lam * x) - mu * ϕ (mu * x)| := by fun_prop
      simpa using this.tendsto lam)
  simpa [DB_D] using hlim

lemma E_contOn {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ} (ht : IsAdmissible t) :
    ContinuousOn (fun lam => E ϕ lam t) (Ioi 0) := by
  intro lam hlam
  have hlam' : 0 < lam := hlam
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (DB_D_tendsto hϕ hlam')
  filter_upwards [Ioi_mem_nhds hlam'] with mu hmu
  rw [Real.dist_eq]
  exact DB_E_dist hϕ ht hlam' hmu

lemma wellPosedFor_of {F c : ℝ → ℝ}
    (husc : UpperSemicontinuousOn (fun lam => F lam - c lam) (Ici 0)) {lam0 L : ℝ} (h0 : 0 ≤ lam0)
    (hL : ∀ lam, L < lam → F lam - c lam < F lam0 - c lam0) : WellPosedFor F c := by
  set f := fun lam => F lam - c lam with hf
  set M := max L lam0
  have hK : IsCompact (Icc 0 M) := isCompact_Icc
  have hKne : (Icc 0 M).Nonempty := ⟨lam0, h0, le_max_right _ _⟩
  obtain ⟨p, hpK, hpmax⟩ := (husc.mono Icc_subset_Ici_self).exists_isMaxOn hKne hK
  have hglob : ∀ μ, 0 ≤ μ → f μ ≤ f p := by
    intro μ hμ
    by_cases hμM : μ ≤ M
    · exact hpmax ⟨hμ, hμM⟩
    · have h1 : f μ < f lam0 := hL μ (lt_of_le_of_lt (le_max_left _ _) (not_le.1 hμM))
      exact h1.le.trans (hpmax ⟨h0, le_max_right _ _⟩)
  set S := {μ | μ ∈ Icc 0 M ∧ f p ≤ f μ}
  have hSne : S.Nonempty := ⟨p, hpK, le_rfl⟩
  have hSbdd : BddAbove S := ⟨M, fun μ hμ => hμ.1.2⟩
  set s := sSup S
  have hps : p ≤ s := le_csSup hSbdd ⟨hpK, le_rfl⟩
  have hs0 : 0 ≤ s := hpK.1.trans hps
  have hfs : f p ≤ f s := by
    by_contra hlt
    push Not at hlt
    have hev := husc s hs0 (f p) hlt
    rw [eventually_nhdsWithin_iff] at hev
    have hfr := mem_closure_iff_frequently.1 (csSup_mem_closure hSne hSbdd)
    obtain ⟨x, hxS, hx⟩ := (hfr.and_eventually hev).exists
    exact absurd (hx (hxS.1.1 : (0:ℝ) ≤ x)) (not_lt.2 hxS.2)
  have hbest : ∀ μ, 0 ≤ μ → f μ ≤ f s := fun μ hμ => (hglob μ hμ).trans hfs
  refine ⟨s, ⟨hs0, hbest⟩, fun μ hμ => ?_⟩
  obtain ⟨hμ0, hμmax⟩ := hμ
  have hμL : μ ≤ L := by
    by_contra h
    have := hL μ (not_le.1 h)
    have := hμmax lam0 h0
    simp only [hf] at *
    linarith
  have hμS : μ ∈ S := ⟨⟨hμ0, hμL.trans (le_max_left _ _)⟩, hμmax p hpK.1⟩
  exact le_csSup hSbdd hμS


private lemma affine_wp {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (k b : ℝ) (hk : 0 < k) :
    WellPosed ϕ (fun μ => k * μ + b) := by
  intro t ht
  have hcont : ContinuousOn (fun μ => E ϕ μ t) (Ici 0) := by
    intro x hx
    rcases (show 0 ≤ x from hx).eq_or_lt with h|h
    · subst x
      rw [← continuousWithinAt_Ioi_iff_Ici]
      simpa [ContinuousWithinAt,E] using (lemma_9 ϕ hϕ).2.2 t ht
    · exact ((E_contOn hϕ ht) x h).continuousAt (Ioi_mem_nhds h) |>.continuousWithinAt
  apply wellPosedFor_of ((hcont.sub (by fun_prop)).upperSemicontinuousOn) (lam0 := 0) (L := 1/k) le_rfl
  intro μ hμ
  have := (div_lt_iff₀' hk).mp hμ
  change E ϕ μ t - (k*μ+b) < E ϕ 0 t - (k*0+b)
  rw [show E ϕ 0 t = 0 by simp [E],mul_zero,zero_add]
  linarith [E_le_one hϕ ht μ]

private lemma calibrate {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {r : ℝ} (hr : 0 < r) (hp : 0 < ϕ r)
    (hH : ∀ z, r ≤ z → z * ϕ z ≤ r * ϕ r)
    (H2 : ∀ c : ℝ → ℝ, MonotoneOn c (Ici 0) → ConvexOn ℝ (Ici 0) c →
      ContDiffOn ℝ 1 c (Ici 0) → WellPosed ϕ c → ∃ d, 0 ≤ d ∧ IsOptimal ϕ c (cutoff d)) :
    ∃ c : ℝ → ℝ, MonotoneOn c (Ici 0) ∧ ConvexOn ℝ (Ici 0) c ∧
      ContDiffOn ℝ 1 c (Ici 0) ∧ WellPosed ϕ c ∧ IsOptimal ϕ c (cutoff r) ∧
      inducedPrecision ϕ c (cutoff r) = 1 ∧ (∀ μ, c μ = 2*r*ϕ r*(μ-1)+(2*cdf ϕ r-1)) := by
  let k := 2 * (r * ϕ r)
  let b := 2 * cdf ϕ r - 1 - k
  let c (μ : ℝ) := k*μ+b
  have hk : 0 < k := mul_pos zero_lt_two (mul_pos hr hp)
  have hmono : MonotoneOn c (Ici 0) := fun _ _ _ _ h => add_le_add_left (mul_le_mul_of_nonneg_left h hk.le) _
  have hconv : ConvexOn ℝ (Ici 0) c := by
    exact ((LinearMap.mul ℝ ℝ k).convexOn (convex_Ici 0)).add_const b
  have hC1 : ContDiffOn ℝ 1 c (Ici 0) := by dsimp [c]; fun_prop
  have hw : WellPosed ϕ c := affine_wp hϕ k b hk
  let F (d μ : ℝ) := 2*cdf ϕ (μ*d)-1-c μ
  have he d μ (hd : 0 ≤ d) (hμ : 0 ≤ μ) : E ϕ μ (cutoff d) - c μ = F d μ := by
    rw [(cutoff_truthful ϕ hϕ d μ hd hμ).2]
  have hder d μ : HasDerivAt (F d) (2*(ϕ (μ*d)*d)-k) μ := by
    have h := ((cdf_deriv ϕ hϕ (μ*d)).comp μ ((hasDerivAt_id' μ).mul_const d)).const_mul 2
    convert! (h.sub_const 1).sub (((hasDerivAt_id' μ).const_mul k).add_const b) using 1 <;> simp [F,c,Function.comp_def]
  have hmonoΦ : Monotone (cdf ϕ) := monotone_of_deriv_nonneg
    (fun x => (cdf_deriv ϕ hϕ x).differentiableAt) (fun x => by rw [(cdf_deriv ϕ hϕ x).deriv]; exact hϕ.2.1 _)
  have hcap d (hd : 0 ≤ d) : inducedPrecision ϕ c (cutoff d) ≤ 1 := by
    let μ := inducedPrecision ϕ c (cutoff d)
    by_contra! h
    have hμ : 1 < μ := h
    have hm := zero_lt_one.trans hμ
    obtain ⟨m,hbest⟩ := hw _ (cutoff_admissible d)
    have hp' : μ = if 0 ≤ E ϕ m (cutoff d) - c m then m else 0 := precision_at hbest
    split at hp'
    swap
    · linarith
    rename_i hir
    rw [← hp'] at hbest hir
    have hb : IsBestPrecision (fun ν => E ϕ ν (cutoff d)) c μ := hbest.1
    have hmax : IsLocalMax (F d) μ := by
      filter_upwards [Ioi_mem_nhds hm] with ν hν
      exact (he d ν hd hν.le).symm.trans_le ((hb.2 ν hν.le).trans_eq (he d μ hd hm.le))
    have hzero := hmax.hasDerivAt_eq_zero (hder d μ)
    have hrd : r ≤ μ*d := by
      by_contra! hlt
      have hG := hmonoΦ hlt.le
      rw [he d μ hd hm.le] at hir
      dsimp [F,c,b] at hir
      nlinarith [mul_pos hk (sub_pos.mpr hμ)]
    have hbound := hH _ hrd
    have hkdef : k = 2*(r*ϕ r) := rfl
    nlinarith [mul_pos hk (sub_pos.mpr hμ),congrArg (fun t : ℝ => μ*t) hzero]
  have hbest : IsBestPrecision (fun ν => E ϕ ν (cutoff r)) c 1 := by
    refine ⟨zero_le_one,?_⟩
    intro μ hm
    dsimp only
    rw [he r μ hr.le hm,he r 1 hr.le zero_le_one]
    have hf : Differentiable ℝ (F r) := fun ν => (hder r ν).differentiableAt
    rcases le_total μ 1 with hh|hh
    · apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hf.continuous.continuousOn hf.differentiableOn _ ⟨hm,hh⟩ ⟨zero_le_one,le_rfl⟩ hh
      intro ν hν
      rw [interior_Icc] at hν
      have hcmp := hϕ.2.2.2.2.2 (mul_nonneg hν.1.le hr.le) hr.le (mul_le_of_le_one_left hr.le hν.2.le)
      rw [(hder r ν).deriv]
      dsimp [k]
      nlinarith [mul_le_mul_of_nonneg_right hcmp hr.le]
    · apply antitoneOn_of_deriv_nonpos (convex_Ici 1) hf.continuous.continuousOn hf.differentiableOn _ (show (1:ℝ) ∈ Ici 1 by simp) hh hh
      intro ν hν
      rw [interior_Ici] at hν
      have hle : r ≤ ν*r := le_mul_of_one_le_left hr.le hν.le
      have hcmp := hϕ.2.2.2.2.2 hr.le (hr.le.trans hle) hle
      rw [(hder r ν).deriv]
      dsimp [k]
      nlinarith [mul_le_mul_of_nonneg_right hcmp hr.le]
  obtain ⟨m,hm⟩ := hw _ (cutoff_admissible r)
  have hb : IsBestPrecision (fun ν => E ϕ ν (cutoff r)) c m := hm.1
  have hIR : 0 ≤ E ϕ m (cutoff r) - c m := by
    have hh := hb.2 1 zero_le_one
    dsimp only at hh
    rw [he r 1 hr.le zero_le_one] at hh
    simp [F,c,b] at hh ⊢
    linarith
  have heq : inducedPrecision ϕ c (cutoff r) = 1 := by
    apply (hcap r hr.le).antisymm
    change 1 ≤ precisionOf _ _
    rw [precision_at hm,if_pos hIR]
    exact hm.2 hbest
  obtain ⟨d,hd,ho⟩ := H2 c hmono hconv hC1 hw
  refine ⟨c,hmono,hconv,hC1,hw,⟨cutoff_admissible r,?_,?_⟩,heq,fun μ => by dsimp [c,b,k]; ring⟩
  · intro t ht
    rw [heq]
    exact (ho.2.1 t ht).trans (hcap d hd)
  · rw [heq]
    exact (cutoff_truthful ϕ hϕ r 1 hr.le zero_le_one).1

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ)
    (H2 : ∀ c : ℝ → ℝ, MonotoneOn c (Set.Ici 0) → ConvexOn ℝ (Set.Ici 0) c →
      ContDiffOn ℝ 1 c (Set.Ici 0) → WellPosed ϕ c → ∃ d, 0 ≤ d ∧ IsOptimal ϕ c (cutoff d))
    (c : ℝ → ℝ) (hmono : MonotoneOn c (Set.Ici 0)) (hconv : ConvexOn ℝ (Set.Ici 0) c)
    (hC1 : ContDiffOn ℝ 1 c (Set.Ici 0)) (hwp : WellPosed ϕ c) (dstar : ℝ) (hd : 0 ≤ dstar)
    (hopt : IsOptimal ϕ c (cutoff dstar))
    (heta : 1 ≤ eta ϕ (inducedPrecision ϕ c (cutoff dstar) * dstar)) :
    ∀ x1 x2 : ℝ, 0 ≤ x1 → x1 < inducedPrecision ϕ c (cutoff dstar) * dstar →
      inducedPrecision ϕ c (cutoff dstar) * dstar ≤ x2 → eta ϕ x1 ≤ eta ϕ x2 := by
  intro x y hx hxr hry
  by_contra! hη
  let p := inducedPrecision ϕ c (cutoff dstar)
  let r := p*dstar
  change x < r at hxr
  change r ≤ y at hry
  have hr := hx.trans_lt hxr
  have hp0 : 0 ≤ p := precision_nonneg ..
  have hp : 0 < p := hp0.lt_of_ne fun h => by simp [r,← h] at hr
  have hpy : 0 < ϕ y := (hϕ.2.1 _).lt_of_ne fun he => by simp [eta,he.symm] at hη
  have hpr := hpy.trans_le (hϕ.2.2.2.2.2 hr.le (hr.le.trans hry) hry)
  have hpx := hpr.trans_le (hϕ.2.2.2.2.2 hx hr.le hxr.le)
  change 1 ≤ eta ϕ r at heta
  have hder : deriv ϕ r < 0 := by
    rw [eta,if_neg hpr.ne'] at heta
    have hh : (1:ℝ) ≤ etaReal ϕ r := by exact_mod_cast heta
    rw [etaReal,le_div_iff₀ hpr] at hh
    by_contra! hn
    nlinarith [mul_nonneg hr.le hn]
  obtain ⟨m,hm⟩ := hwp _ hopt.1
  have heqm : p = if 0 ≤ E ϕ m (cutoff dstar) - c m then m else 0 := precision_at hm
  split at heqm
  swap
  · linarith
  rename_i hIR
  rw [← heqm] at hm hIR
  have hbest : IsBestPrecision (fun μ => E ϕ μ (cutoff dstar)) c p := hm.1
  have hc' : DifferentiableAt ℝ c p := (hC1.differentiableOn one_ne_zero p hp.le).differentiableAt (Ici_mem_nhds hp)
  let F (d μ : ℝ) := E ϕ μ (cutoff d) - c μ
  have hdF d (hd0 : 0 ≤ d) : HasDerivAt (F d) (2*(ϕ (p*d)*d)-deriv c p) p := by
    have hh := ((((cdf_deriv ϕ hϕ (p*d)).comp p ((hasDerivAt_id' p).mul_const d)).const_mul 2).sub_const 1).sub hc'.hasDerivAt
    apply (hh.congr_of_eventuallyEq ?_).congr_deriv (by simp)
    filter_upwards [Ioi_mem_nhds hp] with μ hμ
    change E ϕ μ (cutoff d) - c μ = 2*cdf ϕ (μ*d)-1-c μ
    rw [(cutoff_truthful ϕ hϕ d μ hd0 hμ.le).2]
  have hlocal : IsLocalMax (F dstar) p := by
    filter_upwards [Ioi_mem_nhds hp] with μ hμ
    exact hbest.2 μ hμ.le
  have hFO := hlocal.hasDerivAt_eq_zero (hdF dstar hd)
  have hH (z : ℝ) (hz : r ≤ z) : z*ϕ z ≤ r*ϕ r := by
    let d := z/p
    have hd' : 0 ≤ d := div_nonneg (hr.le.trans hz) hp.le
    have hpz : p*d = z := by dsimp [d]; field_simp
    have hIRd : 0 ≤ F d p := by
      have hΦ : Monotone (cdf ϕ) := monotone_of_deriv_nonneg
        (fun z => (cdf_deriv ϕ hϕ z).differentiableAt) (fun z => by rw [(cdf_deriv ϕ hϕ z).deriv]; exact hϕ.2.1 _)
      change 0 ≤ E ϕ p (cutoff d)-c p
      rw [(cutoff_truthful ϕ hϕ d p hd' hp.le).2,hpz]
      rw [(cutoff_truthful ϕ hϕ dstar p hd hp.le).2] at hIR
      change 0 ≤ 2*cdf ϕ r-1-c p at hIR
      linarith [hΦ hz]
    obtain ⟨v,hv⟩ := hwp _ (cutoff_admissible d)
    have hb : IsBestPrecision (fun μ => E ϕ μ (cutoff d)) c v := hv.1
    have hvIR := hIRd.trans (hb.2 p hp.le)
    have hiv : inducedPrecision ϕ c (cutoff d) = v := (precision_at hv).trans (if_pos hvIR)
    have hvp : v ≤ p := hiv ▸ hopt.2.1 _ (cutoff_admissible d)
    have hnon : 2*(ϕ (p*d)*d)-deriv c p ≤ 0 := by
      rcases hvp.eq_or_lt with h|h
      · have hlocal' : IsLocalMax (F d) p := by
          filter_upwards [Ioi_mem_nhds hp] with μ hμ
          exact h ▸ hb.2 μ hμ.le
        exact (hlocal'.hasDerivAt_eq_zero (hdF d hd')).le
      · have hcon : ConcaveOn ℝ (Ici 0) (F d) := (cutoff_expected_concave ϕ hϕ d hd').1.sub hconv
        have hs := hcon.le_slope_of_hasDerivAt hb.1 hp.le h (hdF d hd')
        rw [slope_def_field] at hs
        exact hs.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hb.2 p hp.le)) (sub_nonneg.mpr h.le))
    rw [hpz] at hnon
    change 2*(ϕ r*dstar)-deriv c p = 0 at hFO
    have hh : (2*(ϕ z*d))*p ≤ (2*(ϕ r*dstar))*p :=
      mul_le_mul_of_nonneg_right (by linarith only [hnon,hFO]) hp.le
    dsimp [r] at *
    nlinarith only [hh,congrArg (fun a : ℝ => ϕ z*a) hpz]
  obtain ⟨c',_,_,_,hw,ho,heq,hc'form⟩ := calibrate hϕ hr hpr hH H2
  have hreal : etaReal ϕ y < etaReal ϕ x := by simpa [eta,hpy.ne',hpx.ne'] using hη
  obtain ⟨t,ht,hh⟩ := affine_perturbation ϕ hϕ r x y hr hx hxr hry hpx hpy hreal hder c' hc'form hw
  exact hh.not_ge ((ho.2.1 _ ht).trans heq.le)
