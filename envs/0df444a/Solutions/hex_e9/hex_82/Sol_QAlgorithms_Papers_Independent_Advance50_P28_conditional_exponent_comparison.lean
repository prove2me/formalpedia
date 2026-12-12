-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P28.conditional_exponent_comparison
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:20:53.606145+00:00
-- url     : https://prove2.me/submissions/9dc17af0-5a25-4541-91b3-009c87e75ee4

import Theorems.hex_3e.hex_11.Thm_QAlgorithms_Papers_Independent_Advance50_P28_conditional_renyi_jensen

noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators Topology
open QAlgorithms.Papers.Independent.Advance50.P28

section Moments

variable {A E : Type*} [Fintype A] [MeasurableSpace E]
  {mu : Measure E} [IsProbabilityMeasure mu] {p : E → A → ℝ}

private def conditionalMoment (mu : Measure E) (p : E → A → ℝ) (s : ℝ) : ℝ :=
  ∫ e, renyiPowerSum (p e) s ∂mu

private theorem atom_le_one (hp : IsConditionalLaw p) (e : E) (a : A) : p e a ≤ 1 := by
  rw [← (hp.1 e).2]
  exact Finset.single_le_sum (fun b _ => (hp.1 e).1 b) (Finset.mem_univ a)

private theorem powerSum_measurable (hp : IsConditionalLaw p) {s : ℝ} (hs : -1 < s) :
    Measurable (fun e => renyiPowerSum (p e) s) :=
  Finset.measurable_fun_sum _ fun a _ =>
    (Real.continuous_rpow_const (by linarith : 0 ≤ 1 + s)).measurable.comp (hp.2 a)

private theorem powerSum_integrable (hp : IsConditionalLaw p) {s : ℝ} (hs : -1 < s) :
    Integrable (fun e => renyiPowerSum (p e) s) mu := by
  refine Integrable.of_bound (powerSum_measurable hp hs).aestronglyMeasurable
    (Fintype.card A : ℝ) (Eventually.of_forall fun e => ?_)
  simp only [renyiPowerSum, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun a _ => Real.rpow_nonneg ((hp.1 e).1 a) _)]
  calc
    ∑ a, (p e a) ^ (1 + s) ≤ ∑ _a : A, (1 : ℝ) := Finset.sum_le_sum fun a _ =>
      Real.rpow_le_one ((hp.1 e).1 a) (atom_le_one hp e a) (by linarith)
    _ = _ := by simp

private theorem moment_zero (hp : IsConditionalLaw p) : conditionalMoment mu p 0 = 1 := by
  have h (e : E) : renyiPowerSum (p e) 0 = 1 := by
    simpa [renyiPowerSum] using (hp.1 e).2
  simp [conditionalMoment, h]

private theorem moment_pos (hp : IsConditionalLaw p) {s : ℝ} (hs : -1 < s) :
    0 < conditionalMoment mu p s := by
  have hpos (e : E) : 0 < renyiPowerSum (p e) s := by
    have hsum : 0 < ∑ a, p e a := by rw [(hp.1 e).2]; exact zero_lt_one
    obtain ⟨a, ha, hpa⟩ := (Finset.sum_pos_iff_of_nonneg (fun b _ => (hp.1 e).1 b)).1 hsum
    exact (Finset.sum_pos_iff_of_nonneg (fun b _ => Real.rpow_nonneg ((hp.1 e).1 b) _)).2
      ⟨a, ha, Real.rpow_pos_of_pos hpa _⟩
  have hsupp : Function.support (fun e => renyiPowerSum (p e) s) = univ :=
    eq_univ_of_forall fun e => (hpos e).ne'
  rw [conditionalMoment, integral_pos_iff_support_of_nonneg (fun e => (hpos e).le)
    (powerSum_integrable hp hs), hsupp]
  simp

/-- A uniform bound for the exponent derivative, even as an atom approaches zero. -/
private theorem norm_rpow_mul_log_le {x c q : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hc : 0 < c) (hcq : c ≤ q) : ‖x ^ q * Real.log x‖ ≤ 1 / c := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hc.le]
  have hb := (Real.abs_log_mul_self_lt (x ^ c) (Real.rpow_pos_of_pos hx c)
    (Real.rpow_le_one hx.le hx1 hc.le)).le
  rw [Real.log_rpow hx, mul_assoc, abs_mul, abs_of_pos hc] at hb
  calc
    ‖x ^ q * Real.log x‖ = x ^ q * |Real.log x| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    _ ≤ x ^ c * |Real.log x| :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hx hx1 hcq) (abs_nonneg _)
    _ ≤ 1 / c := (le_div_iff₀ hc).2 (by simpa [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le c),
      mul_comm, mul_left_comm, mul_assoc] using hb)

/-- Differentiation under the integral on the domain of positive power orders. -/
private theorem moment_hasDerivAt (hp : IsConditionalLaw p) {s : ℝ} (hs : -1 < s) :
    HasDerivAt (conditionalMoment mu p)
      (∫ e, ∑ a, (p e a) ^ (1 + s) * Real.log (p e a) ∂mu) s := by
  let c : ℝ := (1 + s) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hc' : c - 1 < s := by dsimp [c]; linarith
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t e => renyiPowerSum (p e) t)
    (F' := fun t e => ∑ a, (p e a) ^ (1 + t) * Real.log (p e a))
    (bound := fun _ => (Fintype.card A : ℝ) * (1 / c))
    (Ioi_mem_nhds hc') ?_ (powerSum_integrable hp hs) ?_ ?_ (integrable_const _) ?_).2
  · filter_upwards [Ioi_mem_nhds hs] with t ht
    exact (powerSum_measurable hp ht).aestronglyMeasurable
  · exact (Finset.measurable_fun_sum _ fun a _ =>
      ((Real.continuous_rpow_const (by linarith : 0 ≤ 1 + s)).measurable.comp (hp.2 a)).mul
        (Real.measurable_log.comp (hp.2 a))).aestronglyMeasurable
  · refine Eventually.of_forall fun e t ht => ?_
    have ht' : c - 1 < t := ht
    calc
      ‖∑ a, (p e a) ^ (1 + t) * Real.log (p e a)‖ ≤
          ∑ a, ‖(p e a) ^ (1 + t) * Real.log (p e a)‖ := norm_sum_le _ _
      _ ≤ ∑ _a : A, (1 / c) := Finset.sum_le_sum fun a _ =>
        norm_rpow_mul_log_le ((hp.1 e).1 a) (atom_le_one hp e a) hc (by linarith)
      _ = _ := by simp
  · refine Eventually.of_forall fun e t ht => ?_
    have ht' : c - 1 < t := ht
    unfold renyiPowerSum
    apply HasDerivAt.fun_sum
    intro a _
    rcases ((hp.1 e).1 a).eq_or_lt with ha | ha
    · rw [← ha, Real.log_zero, mul_zero]
      apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      have ht'' : (-1 : ℝ) < t := by linarith
      filter_upwards [Ioi_mem_nhds ht''] with u hu
      have hu' : (-1 : ℝ) < u := hu
      exact Real.zero_rpow (by linarith : 1 + u ≠ 0)
    · simpa [mul_comm] using ((hasDerivAt_id t).const_add 1).const_rpow ha

private theorem numerator_eq_neg_log (hp : IsConditionalLaw p) (s : ℝ) :
    conditionalRenyiNumerator mu p s = -Real.log (conditionalMoment mu p s) := by
  by_cases hs : s = 0
  · subst s; simp [conditionalRenyiNumerator, moment_zero hp]
  · simp [conditionalRenyiNumerator, hs, conditionalMoment]

private theorem exists_pos_numerator_sub_rate (hp : IsConditionalLaw p) {R : ℝ}
    (hent : R < integratedFiberEntropyNats mu p) :
    ∃ s ∈ Icc (0 : ℝ) 1, 0 < conditionalRenyiNumerator mu p s - s * R := by
  let g : ℝ → ℝ := fun s => -Real.log (conditionalMoment mu p s) - s * R
  have hM := moment_hasDerivAt (mu := mu) hp (s := 0) (by norm_num)
  have hd : HasDerivAt g (integratedFiberEntropyNats mu p - R) 0 := by
    have hlog := hM.log (by rw [moment_zero hp]; exact one_ne_zero)
    have hgder := (hlog.neg.sub ((hasDerivAt_id (0 : ℝ)).mul_const R)).congr_of_eventuallyEq
      (f₁ := g) (Eventually.of_forall fun _ => rfl)
    simpa [integratedFiberEntropyNats, moment_zero hp, integral_neg] using hgder
  have hg : g 0 = 0 := by simp [g, moment_zero hp]
  have hlocal := (hasDerivAt_iff_tendsto_slope.mp hd).eventually
    (eventually_gt_nhds (sub_pos.mpr hent))
  have hnear : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧ 0 < g s := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hlocal.filter_mono (nhdsGT_le_nhdsNE 0)]
      with s hs hsl
    exact ⟨hs, pos_of_slope_pos hs.1 hsl hg⟩
  obtain ⟨s, hs, hgs⟩ := hnear.exists
  exact ⟨s, ⟨hs.1.le, hs.2.le⟩, by simpa [g, numerator_eq_neg_log hp] using hgs⟩

private theorem phi_at_zero (hp : IsConditionalLaw p) : conditionalPhi mu p 0 = 0 := by
  have h (e : E) : ∑ a, p e a = 1 := (hp.1 e).2
  simp [conditionalPhi, h]

/-- Integrating the powered fiber moment gives at least the moment of order two. -/
private theorem log_moment_one_le_phi (hp : IsConditionalLaw p) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    Real.log (conditionalMoment mu p 1) ≤ conditionalPhi mu p (s / (1 + s)) := by
  let r : ℝ := 1 / (1 + s)
  have hs' : 0 < 1 + s := by linarith [hs.1]
  have hr : 0 < r := one_div_pos.mpr hs'
  have hr1 : r ≤ 1 := (div_le_iff₀ hs').2 (by linarith [hs.1])
  have hle (e : E) : renyiPowerSum (p e) s ≤ 1 := by
    rw [← (hp.1 e).2]
    exact Finset.sum_le_sum fun a _ =>
      Real.rpow_le_self_of_le_one ((hp.1 e).1 a) (atom_le_one hp e a) (by linarith [hs.1])
  have hnonneg (e : E) : 0 ≤ renyiPowerSum (p e) s :=
    Finset.sum_nonneg fun a _ => Real.rpow_nonneg ((hp.1 e).1 a) _
  have hint : Integrable (fun e => renyiPowerSum (p e) s ^ r) mu := by
    refine Integrable.of_bound
      ((Real.continuous_rpow_const hr.le).measurable.comp
        (powerSum_measurable hp (by linarith [hs.1]))).aestronglyMeasurable 1
      (Eventually.of_forall fun e => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hnonneg e) _)]
    exact Real.rpow_le_one (hnonneg e) (hle e) hr.le
  have hm : conditionalMoment mu p 1 ≤ ∫ e, renyiPowerSum (p e) s ^ r ∂mu := by
    refine integral_mono (powerSum_integrable hp (by norm_num)) hint fun e => ?_
    calc
      renyiPowerSum (p e) 1 ≤ renyiPowerSum (p e) s := Finset.sum_le_sum fun a _ =>
        Real.rpow_le_rpow_of_exponent_ge' ((hp.1 e).1 a) (atom_le_one hp e a)
          (by linarith [hs.1]) (by linarith [hs.2])
      _ = renyiPowerSum (p e) s ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' (hnonneg e) (hle e) hr.le hr1
  have ht : 1 - s / (1 + s) = r := by
    dsimp [r]; field_simp; ring
  have hinv : 1 / r = 1 + s := by simp [r]
  rw [conditionalPhi, ht, hinv]
  exact Real.log_le_log (moment_pos hp (by norm_num)) hm

end Moments

private theorem sSup_image_of_isMaxOn {f : ℝ → ℝ} {S : Set ℝ} {s : ℝ}
    (hs : s ∈ S) (hmax : IsMaxOn f S s) : sSup (f '' S) = f s :=
  IsGreatest.csSup_eq ⟨mem_image_of_mem f hs, by
    rintro _ ⟨t, ht, rfl⟩
    exact hmax ht⟩

theorem solution {A E : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace E] (mu : Measure E) [IsProbabilityMeasure mu]
    (p : E → A → ℝ) (hp : IsConditionalLaw p) (R : ℝ)
    (hR : 0 ≤ R) (hent : R < integratedFiberEntropyNats mu p) :
    conditionalHExponent mu p R ≤ conditionalPhiExponent mu p R ∧
    conditionalTildeExponent mu p R ≤ conditionalHExponent mu p R ∧
    (conditionalPhiExponent mu p R = conditionalHExponent mu p R ↔
      ∃ s ∈ Set.Icc (0 : ℝ) 1,
        -conditionalPhi mu p (s / (1 + s)) - s * R / (1 + s) =
          conditionalPhiExponent mu p R ∧
        ∃ c : ℝ, ∀ᵐ e ∂mu, fiberRenyi (p e) s = c) ∧
    (conditionalHExponent mu p R = conditionalTildeExponent mu p R ↔
      conditionalHExponent mu p R = (conditionalRenyiNumerator mu p 1 - R) / 2) := by
  let S := Icc (0 : ℝ) 1
  let N : ℝ → ℝ := fun s => conditionalRenyiNumerator mu p s - s * R
  let H : ℝ → ℝ := fun s => N s / (1 + s)
  let T : ℝ → ℝ := fun s => N s / 2
  let F : ℝ → ℝ := fun s => -conditionalPhi mu p (s / (1 + s)) - s * R / (1 + s)
  let h := conditionalHExponent mu p R
  let t := conditionalTildeExponent mu p R
  let f := conditionalPhiExponent mu p R
  change h ≤ f ∧ t ≤ h ∧
    (f = h ↔ ∃ s ∈ S, F s = f ∧ ∃ c : ℝ, ∀ᵐ e ∂mu, fiberRenyi (p e) s = c) ∧
    (h = t ↔ h = (conditionalRenyiNumerator mu p 1 - R) / 2)
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ S := ⟨zero_le_one, le_rfl⟩
  have hS : IsCompact S := isCompact_Icc
  have hd (s : ℝ) (hs : s ∈ S) : 0 < 1 + s := by linarith [hs.1]
  have hN : ContinuousOn N S := by
    simp only [N, numerator_eq_neg_log hp]
    refine ContinuousOn.sub ?_ (continuous_id.mul continuous_const).continuousOn
    refine ContinuousOn.neg (ContinuousOn.log ?_ ?_)
    · exact fun s hs => (moment_hasDerivAt hp (by linarith [hs.1])).continuousAt.continuousWithinAt
    · exact fun s hs => (moment_pos hp (by linarith [hs.1])).ne'
  have hH : ContinuousOn H S := hN.div (continuous_const.add continuous_id).continuousOn
    fun s hs => (hd s hs).ne'
  have hT : ContinuousOn T S := hN.div_const 2
  obtain ⟨a, ha, hamax⟩ := hS.exists_isMaxOn ⟨0, h0⟩ hH
  obtain ⟨b, hb, hbmax⟩ := hS.exists_isMaxOn ⟨0, h0⟩ hT
  have hah : H a = h := (sSup_image_of_isMaxOn ha hamax).symm
  have hbt : T b = t := (sSup_image_of_isMaxOn hb hbmax).symm
  have hHle (s : ℝ) (hs : s ∈ S) : H s ≤ h := hah ▸ hamax hs
  have hTle (s : ℝ) (hs : s ∈ S) : T s ≤ t := hbt ▸ hbmax hs
  obtain ⟨s, hs, hNs⟩ := exists_pos_numerator_sub_rate hp hent
  have hpos : 0 < h := (div_pos hNs (hd s hs)).trans_le (hHle s hs)
  have hH0 : H 0 = 0 := by simp [H, N, conditionalRenyiNumerator]
  have hF0 : F 0 = 0 := by simp [F, phi_at_zero hp]
  have hFsup : f = sSup (F '' S) := by
    dsimp [f, conditionalPhiExponent]
    congr 1
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hud : 0 < 1 - u := by linarith [hu.2]
      have hv : u / (1 - u) ∈ S := ⟨div_nonneg hu.1 hud.le,
        (div_le_iff₀ hud).2 (by linarith [hu.2])⟩
      have he : (u / (1 - u)) / (1 + u / (1 - u)) = u := by
        have hvd := (hd _ hv).ne'
        field_simp [hud.ne', hvd]
        ring
      refine ⟨u / (1 - u), hv, ?_⟩
      simp only [F, ← div_mul_eq_mul_div, he]
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s / (1 + s), ⟨div_nonneg hs.1 (hd s hs).le,
        (div_le_iff₀ (hd s hs)).2 (by linarith [hs.2])⟩, ?_⟩
      simp [F, div_mul_eq_mul_div]
  have hFbdd : BddAbove (F '' S) := by
    refine ⟨-Real.log (conditionalMoment mu p 1), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    have hsub := div_nonneg (mul_nonneg hs.1 hR) (hd s hs).le
    have hlog := log_moment_one_le_phi (mu := mu) hp hs
    dsimp [F]
    linarith
  have hFle (s : ℝ) (hs : s ∈ S) : F s ≤ f := by
    rw [hFsup]
    exact le_csSup hFbdd (mem_image_of_mem F hs)
  have hpoint {s : ℝ} (hs : 0 < s) : H s ≤ F s ∧
      (H s = F s ↔ ∃ c : ℝ, ∀ᵐ e ∂mu, fiberRenyi (p e) s = c) := by
    obtain ⟨hj, he⟩ := conditional_renyi_jensen mu p hp s hs
    have hrewrite : H s = conditionalRenyiNumerator mu p s / (1 + s) - s * R / (1 + s) := by
      simp only [H, N, sub_div]
    rw [hrewrite]
    simp only [neg_div] at hj he
    dsimp [F]
    refine ⟨by linarith, ?_⟩
    rw [← he]
    constructor <;> intro heq <;> linarith
  have haf : H a ≤ F a := by
    rcases (show 0 ≤ a from ha.1).eq_or_lt with hea | hap
    · rw [← hea, hH0, hF0]
    · exact (hpoint hap).1
  have hhf : h ≤ f := hah ▸ haf.trans (hFle a ha)
  have hscale (s : ℝ) (hs : s ∈ S) : T s = (1 + s) / 2 * H s := by
    dsimp [T, H]
    field_simp [(hd s hs).ne']
  have hscaled (s : ℝ) (hs : s ∈ S) : T s ≤ (1 + s) / 2 * h := by
    rw [hscale s hs]
    exact mul_le_mul_of_nonneg_left (hHle s hs) (by positivity [hd s hs])
  have hth : t ≤ h := by
    rw [← hbt]
    calc
      T b ≤ (1 + b) / 2 * h := hscaled b hb
      _ ≤ 1 * h := mul_le_mul_of_nonneg_right (by linarith [hb.2]) hpos.le
      _ = h := one_mul h
  refine ⟨hhf, hth, ?_, ?_⟩
  · constructor
    · intro heq
      have haem : H a = F a := le_antisymm haf (by simpa [heq, hah] using hFle a ha)
      have hap : 0 < a := lt_of_le_of_ne ha.1 (by
        intro hea
        have : H a = 0 := by rw [← hea, hH0]
        exact hpos.ne' (hah.symm.trans this))
      exact ⟨a, ha, haem.symm.trans (hah.trans heq.symm), (hpoint hap).2.mp haem⟩
    · rintro ⟨s, hs, hsf, hc⟩
      have hsp : 0 < s := lt_of_le_of_ne hs.1 (by
        intro heq
        have : F s = 0 := by rw [← heq, hF0]
        exact (hpos.trans_le hhf).ne' (hsf.symm.trans this))
      exact le_antisymm (hsf ▸ ((hpoint hsp).2.mpr hc ▸ hHle s hs)) hhf
  · have hT1 : T 1 = (conditionalRenyiNumerator mu p 1 - R) / 2 := by simp [T, N]
    rw [← hT1]
    constructor
    · intro heq
      have hb1 : b = 1 := by
        by_contra hne
        have hlt : (1 + b) / 2 * h < 1 * h :=
          mul_lt_mul_of_pos_right (by linarith [lt_of_le_of_ne hb.2 hne]) hpos
        exact (hscaled b hb |>.trans_lt (by simpa using hlt)).ne (hbt.trans heq.symm)
      rw [← hb1, hbt, heq]
    · intro heq
      exact le_antisymm (heq ▸ hTle 1 h1) hth
