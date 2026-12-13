-- Prove2me | solution 1 for PerishableInventory.integrated_charge_bound
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:51:38.860431+00:00
-- url     : https://prove2.me/submissions/43544307-3a42-4cd1-bb76-d73adb3c78c9

import Mathlib

/-! Direct proof of `PerishableInventory.integrated_charge_bound` (eq. (B.5), proof of Theorem 1).
Steps: Q >= 0; kappa(u) = min(A'(u)/A(u), 1/u) is upper semicontinuous on [x,1] and attains its
maximum K at t; A(v) >= e^(Kv-1)/K on [x,1/K]; G <= Q/A on [x,t); a comparison (Gronwall) bound on
[t,1]; and e^(1-Kx) - e^(1-K) <= e(1-x)x^(x/(1-x)) by weighted AM-GM. -/

open MeasureTheory Filter Topology Set

lemma icb_amgm (x K : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    Real.exp (1 - K * x) - Real.exp (1 - K) ≤ Real.exp 1 * (1 - x) * x ^ (x / (1 - x)) := by
  set y := Real.exp (-K) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have h1 : Real.exp (1 - K * x) = Real.exp 1 * y ^ x := by
    rw [hy, ← Real.exp_mul, ← Real.exp_add]; ring_nf
  have h2 : Real.exp (1 - K) = Real.exp 1 * y := by
    rw [hy, ← Real.exp_add]; ring_nf
  have hp : 0 ≤ x ^ (x / (1 - x)) := Real.rpow_nonneg hx0.le _
  have key : y ^ x ≤ y + (1 - x) * x ^ (x / (1 - x)) := by
    have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := x) (w₂ := 1 - x) (p₁ := y / x)
      (p₂ := x ^ (x / (1 - x))) hx0.le (by linarith) (div_nonneg hy0.le hx0.le) hp (by ring)
    have hx1' : (1 - x) ≠ 0 := by linarith
    have e1 : (y / x) ^ x * (x ^ (x / (1 - x))) ^ (1 - x) = y ^ x := by
      rw [← Real.rpow_mul hx0.le, div_mul_cancel₀ _ hx1', Real.div_rpow hy0.le hx0.le,
        div_mul_cancel₀]
      exact (Real.rpow_pos_of_pos hx0 x).ne'
    have e2 : x * (y / x) = y := mul_div_cancel₀ y hx0.ne'
    rw [e1, e2] at h
    exact h
  rw [h1, h2]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith [mul_le_mul_of_nonneg_left key he.le]

lemma icb_slope (A A' : ℝ → ℝ)
    (hAv : ConvexOn ℝ (Set.Ioc 0 1) A)
    (hA' : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt A (A' u) (Set.Ici u) u) :
    ∀ w ∈ Set.Ioo (0:ℝ) 1, ∀ z, w < z → z ≤ 1 → A' w ≤ (A z - A w) / (z - w) := by
  intro w hw z hwz hz1
  have h := hAv.le_slope_of_hasDerivWithinAt_Ioi (x := w) (y := z) ⟨hw.1, hw.2.le⟩
    ⟨hw.1.trans hwz, hz1⟩ hwz ((hA' w hw).mono Set.Ioi_subset_Ici_self)
  rwa [slope_def_field] at h


lemma icb_tail (G : ℝ → ℝ) (t K c : ℝ) (ht1 : t < 1) (hK : 0 < K)
    (hG : ∀ v, 0 ≤ G v) (hGi : IntervalIntegrable G MeasureTheory.volume t 1)
    (hb : ∀ v ∈ Set.Icc t 1, G v + K * ∫ a in t..v, G a ≤ c) :
    ∫ v in t..1, G v ≤ c / K * (1 - Real.exp (-(K * (1 - t)))) := by
  set F : ℝ → ℝ := fun v => ∫ a in t..v, G a with hF
  have hGii : ∀ a b, a ∈ Set.Icc t 1 → b ∈ Set.Icc t 1 → IntervalIntegrable G volume a b :=
    fun a b ha hb => hGi.mono_set (by rw [Set.uIcc_of_le ht1.le]; exact Set.uIcc_subset_Icc ha hb)
  have hFc : ContinuousOn F (Set.Icc t 1) := by
    have := intervalIntegral.continuousOn_primitive_interval' (μ := volume) hGi
      (a := t) Set.left_mem_uIcc
    rwa [Set.uIcc_of_le ht1.le] at this
  have hdiff : ∀ v ∈ Set.Icc t 1, ∀ y ∈ Set.Icc t 1, F y - F v = ∫ a in v..y, G a := by
    intro v hv y hy
    exact intervalIntegral.integral_interval_sub_left (hGii t y ⟨le_rfl, ht1.le⟩ hy)
      (hGii t v ⟨le_rfl, ht1.le⟩ hv)
  have hFmono : ∀ v ∈ Set.Icc t 1, ∀ y ∈ Set.Icc t 1, v ≤ y → F v ≤ F y := by
    intro v hv y hy hvy
    have h1 := hdiff v hv y hy
    have h2 : 0 ≤ ∫ a in v..y, G a := intervalIntegral.integral_nonneg hvy (fun u _ => hG u)
    linarith
  have hslope : ∀ v ∈ Set.Ico t 1, ∀ z ∈ Set.Ioc v 1, slope F v z ≤ c - K * F v := by
    intro v hv z hz
    have hv' : v ∈ Set.Icc t 1 := ⟨hv.1, hv.2.le⟩
    have hz' : z ∈ Set.Icc t 1 := ⟨hv.1.trans hz.1.le, hz.2⟩
    rw [slope_def_field]
    have hle : ∫ a in v..z, G a ≤ ∫ a in v..z, (c - K * F v) := by
      apply intervalIntegral.integral_mono_on hz.1.le (hGii v z hv' hz') intervalIntegrable_const
      intro y hy
      have hy' : y ∈ Set.Icc t 1 := ⟨hv.1.trans hy.1, hy.2.trans hz.2⟩
      have h1 := hb y hy'
      have h2 := hFmono v hv' y hy' hy.1
      have h3 : K * F v ≤ K * F y := mul_le_mul_of_nonneg_left h2 hK.le
      have : F y = ∫ a in t..y, G a := rfl
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    rw [div_le_iff₀ (by linarith [hz.1])]
    have := hdiff v hv' z hz'
    linarith
  have key : ∀ ε, 0 < ε → F 1 ≤ c / K * (1 - Real.exp (-(K * (1 - t)))) + ε := by
    intro ε hε
    have hK0 : K ≠ 0 := hK.ne'
    have hB' : ∀ v, HasDerivAt (fun v => c / K * (1 - Real.exp (-(K * (v - t)))) + ε)
        (c * Real.exp (-(K * (v - t)))) v := by
      intro v
      have h1 : HasDerivAt (fun v => -(K * (v - t))) (-(K * 1)) v :=
        (((hasDerivAt_id v).sub_const t).const_mul K).neg
      have h2 := h1.exp
      have h3 := ((h2.const_sub 1).const_mul (c / K)).add_const ε
      exact h3.congr_deriv (by field_simp)
    have hf' : ∀ v ∈ Set.Ico t 1, ∀ r, (fun v => c - K * F v) v < r →
        ∃ᶠ z in 𝓝[>] v, slope F v z < r := by
      intro v hv r hr
      have hev : ∀ᶠ z in 𝓝[>] v, slope F v z < r := by
        filter_upwards [Ioo_mem_nhdsGT hv.2] with z hz
        exact lt_of_le_of_lt (hslope v hv z ⟨hz.1, hz.2.le⟩) hr
      exact hev.frequently
    have ha : F t ≤ (fun v => c / K * (1 - Real.exp (-(K * (v - t)))) + ε) t := by
      simp [F, hε.le]
    have hBc : ContinuousOn (fun v => c / K * (1 - Real.exp (-(K * (v - t)))) + ε) (Set.Icc t 1) :=
      Continuous.continuousOn (by fun_prop)
    have hBd : ∀ v ∈ Set.Ico t 1, HasDerivWithinAt
        (fun v => c / K * (1 - Real.exp (-(K * (v - t)))) + ε)
        ((fun v => c * Real.exp (-(K * (v - t)))) v) (Set.Ici v) v :=
      fun v _ => (hB' v).hasDerivWithinAt
    have hbd : ∀ v ∈ Set.Ico t 1, F v = (fun v => c / K * (1 - Real.exp (-(K * (v - t)))) + ε) v →
        (fun v => c - K * F v) v < (fun v => c * Real.exp (-(K * (v - t)))) v := by
      intro v _ hFB
      simp only at hFB ⊢
      rw [hFB]
      have e : c - K * (c / K * (1 - Real.exp (-(K * (v - t)))) + ε)
          = c * Real.exp (-(K * (v - t))) - K * ε := by
        field_simp
        ring
      rw [e]
      linarith [mul_pos hK hε]
    have hcomp := image_le_of_liminf_slope_right_lt_deriv_boundary' hFc hf' ha hBc hBd hbd
      (show (1:ℝ) ∈ Set.Icc t 1 from ⟨ht1.le, le_rfl⟩)
    simpa using hcomp
  exact le_of_forall_pos_le_add key

lemma icb_lower (A A' : ℝ → ℝ) (x K : ℝ) (hx0 : 0 < x) (hK1 : 1 ≤ K)
    (hAu : ∀ u ∈ Set.Ioc (0 : ℝ) 1, u ≤ A u)
    (hAc : ContinuousOn A (Set.Ioc 0 1))
    (hA' : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt A (A' u) (Set.Ici u) u)
    (hle : ∀ w ∈ Set.Ico x (1 / K), A' w ≤ K * A w) :
    ∀ v ∈ Set.Icc x (1 / K), Real.exp (K * v - 1) ≤ K * A v := by
  intro v hv
  have hK0 : 0 < K := by linarith
  have hK1' : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK1
  have hsub : Set.Icc v (1 / K) ⊆ Set.Ioc 0 1 :=
    fun w hw => ⟨by linarith [hv.1, hw.1], hw.2.trans hK1'⟩
  have hfc : ContinuousOn (fun w => A w * Real.exp (-(K * w))) (Set.Icc v (1 / K)) :=
    (hAc.mono hsub).mul (Continuous.continuousOn (by fun_prop))
  have hfd : ∀ w ∈ Set.Ico v (1 / K), HasDerivWithinAt (fun w => A w * Real.exp (-(K * w)))
      (A' w * Real.exp (-(K * w)) + A w * (Real.exp (-(K * w)) * (-(K * 1)))) (Set.Ici w) w := by
    intro w hw
    have hw01 : w ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hv.1, hw.1], lt_of_lt_of_le hw.2 hK1'⟩
    have h1 := hA' w hw01
    have h2 : HasDerivAt (fun w => Real.exp (-(K * w))) (Real.exp (-(K * w)) * (-(K * 1))) w :=
      (((hasDerivAt_id w).const_mul K).neg).exp
    exact h1.mul h2.hasDerivWithinAt
  have hbound : ∀ w ∈ Set.Ico v (1 / K),
      A' w * Real.exp (-(K * w)) + A w * (Real.exp (-(K * w)) * (-(K * 1))) ≤ (fun _ => (0:ℝ)) w := by
    intro w hw
    have := hle w ⟨le_trans hv.1 hw.1, hw.2⟩
    have hp := Real.exp_pos (-(K * w))
    show _ ≤ (0:ℝ)
    nlinarith
  have hcomp := image_le_of_deriv_right_le_deriv_boundary hfc hfd
    (B := fun _ => A v * Real.exp (-(K * v))) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun _ _ => hasDerivWithinAt_const _ _ _) hbound (show 1 / K ∈ Set.Icc v (1 / K) from ⟨hv.2, le_rfl⟩)
  have hA1K : 1 / K ≤ A (1 / K) := hAu (1 / K) ⟨by positivity, hK1'⟩
  have e1 : K * (1 / K) = 1 := by field_simp
  rw [e1] at hcomp
  have e2 : Real.exp (K * v - 1) = Real.exp (K * v) * Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (-(K * v)) * Real.exp (K * v) = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (K * v)
  have hpos2 := Real.exp_pos (-1)
  have h4 : 1 / K * Real.exp (-1) ≤ A v * Real.exp (-(K * v)) :=
    le_trans (mul_le_mul_of_nonneg_right hA1K hpos2.le) hcomp
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hK0.le hpos.le)
  calc Real.exp (K * v - 1) = (K * Real.exp (K * v)) * (1 / K * Real.exp (-1)) := by
        rw [e2]; field_simp
    _ ≤ (K * Real.exp (K * v)) * (A v * Real.exp (-(K * v))) := h5
    _ = K * A v * (Real.exp (-(K * v)) * Real.exp (K * v)) := by ring
    _ = K * A v := by rw [e3, mul_one]

lemma icb_usc (A A' : ℝ → ℝ) (x : ℝ) (hx0 : 0 < x)
    (hAu : ∀ u ∈ Set.Ioc (0 : ℝ) 1, u ≤ A u)
    (hAc : ContinuousOn A (Set.Ioc 0 1))
    (hsl : ∀ w ∈ Set.Ioo (0:ℝ) 1, ∀ z, w < z → z ≤ 1 → A' w ≤ (A z - A w) / (z - w))
    (hA' : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt A (A' u) (Set.Ici u) u) :
    UpperSemicontinuousOn (fun w => if w < 1 then min (A' w / A w) (1 / w) else 1)
      (Set.Icc x 1) := by
  intro u hu y hy
  have hu0 : 0 < u := lt_of_lt_of_le hx0 hu.1
  have hk1 : ∀ w ∈ Set.Icc x 1, (if w < 1 then min (A' w / A w) (1 / w) else 1) ≤ 1 / w := by
    intro w hw
    split_ifs with h
    · exact min_le_right _ _
    · have : w = 1 := le_antisymm hw.2 (not_lt.mp h)
      subst this; norm_num
  have hinv : ∀ y', 1 / u < y' → ∀ᶠ w in 𝓝[Set.Icc x 1] u,
      (if w < 1 then min (A' w / A w) (1 / w) else 1) < y' := by
    intro y' hy'
    have hc : ContinuousAt (fun w : ℝ => 1 / w) u :=
      continuousAt_const.div₀ continuousAt_id hu0.ne'
    have hev : ∀ᶠ w in 𝓝 u, 1 / w < y' := Filter.Tendsto.eventually hc (eventually_lt_nhds hy')
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with w hw1 hw2
    exact lt_of_le_of_lt (hk1 w hw2) hw1
  by_cases hu1 : u < 1
  · simp only [hu1, if_true] at hy
    rcases min_lt_iff.mp hy with h | h
    · have hu01 : u ∈ Set.Ioo (0:ℝ) 1 := ⟨hu0, hu1⟩
      have hApos : 0 < A u := lt_of_lt_of_le hu0 (hAu u ⟨hu0, hu1.le⟩)
      have h' : A' u < y * A u := by rwa [div_lt_iff₀ hApos] at h
      set c := y * A u - A' u with hc
      have hcpos : 0 < c := by linarith
      have hAcu : ContinuousAt A u := hAc.continuousAt (Ioc_mem_nhds hu0 hu1)
      have htend : Tendsto (slope A u) (𝓝[>] u) (𝓝 (A' u)) :=
        (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl u)).mp
          ((hA' u hu01).mono Set.Ioi_subset_Ici_self)
      have hev1 : ∀ᶠ z in 𝓝[>] u, slope A u z < A' u + c / 3 :=
        htend.eventually (eventually_lt_nhds (by linarith))
      obtain ⟨z, hz1, hz2⟩ := (hev1.and (Ioo_mem_nhdsGT hu1)).exists
      have hzu : z - u ≠ 0 := by linarith [hz2.1]
      have hg : ContinuousAt (fun w => (A z - A w) / (z - w)) u :=
        (continuousAt_const.sub hAcu).div₀ (continuousAt_const.sub continuousAt_id) hzu
      have hgu : (A z - A u) / (z - u) < A' u + c / 3 := by rwa [slope_def_field] at hz1
      have hev2 : ∀ᶠ w in 𝓝 u, (A z - A w) / (z - w) < A' u + 2 * c / 3 :=
        Filter.Tendsto.eventually hg (eventually_lt_nhds (by linarith))
      have hev3 : ∀ᶠ w in 𝓝 u, A' u + 2 * c / 3 < y * A w :=
        Filter.Tendsto.eventually (Filter.Tendsto.const_mul y hAcu) (eventually_gt_nhds (by linarith))
      have hev4 : ∀ᶠ w in 𝓝 u, w < z := eventually_lt_nhds hz2.1
      have hev5 : ∀ᶠ w in 𝓝 u, 0 < w := eventually_gt_nhds hu0
      filter_upwards [nhdsWithin_le_nhds (hev2.and (hev3.and (hev4.and hev5))),
        self_mem_nhdsWithin] with w hw hwI
      obtain ⟨hw2, hw3, hw4, hw5⟩ := hw
      have hw1 : w < 1 := lt_of_lt_of_le hw4 hz2.2.le
      simp only [hw1, if_true]
      apply lt_of_le_of_lt (min_le_left _ _)
      have hAw : 0 < A w := lt_of_lt_of_le hw5 (hAu w ⟨hw5, hw1.le⟩)
      rw [div_lt_iff₀ hAw]
      have := hsl w ⟨hw5, hw1⟩ z hw4 hz2.2.le
      linarith
    · exact hinv y h
  · have hu1' : u = 1 := le_antisymm hu.2 (not_lt.mp hu1)
    simp only [hu1, if_false] at hy
    apply hinv y
    rw [hu1']; simpa using hy

theorem solution (G A A' : ℝ → ℝ) (Q x : ℝ) (hx0 : 0 < x) (hx1 : x < 1)
    (hG : ∀ v, 0 ≤ G v) (hGi : IntervalIntegrable G MeasureTheory.volume 0 1)
    (hAu : ∀ u ∈ Set.Ioc (0 : ℝ) 1, u ≤ A u)
    (hAc : ContinuousOn A (Set.Ioc 0 1)) (hAv : ConvexOn ℝ (Set.Ioc 0 1) A)
    (hA' : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt A (A' u) (Set.Ici u) u)
    (hjoint : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Icc u 1,
      A u * G v + A' u * ∫ a in u..v, G a ≤ Q) :
    ∫ v in x..1, G v ≤ Q * (Real.exp 1 * (1 - x) * x ^ (x / (1 - x))) := by
  -- (a) pointwise bound A v * G v ≤ Q and Q ≥ 0
  have hGA : ∀ v ∈ Set.Ioo (0:ℝ) 1, A v * G v ≤ Q := by
    intro v hv
    have := hjoint v hv v ⟨le_rfl, hv.2.le⟩
    simpa using this
  have hQ : 0 ≤ Q := by
    have h1 := hGA x ⟨hx0, hx1⟩
    have h2 : 0 ≤ A x := le_trans hx0.le (hAu x ⟨hx0, hx1.le⟩)
    nlinarith [hG x, mul_nonneg h2 (hG x)]
  have hsl := icb_slope A A' hAv hA'
  -- (c) selection: t maximizes kappa on [x, 1], K = kappa t
  obtain ⟨t, ht, htmax⟩ := (icb_usc A A' x hx0 hAu hAc hsl hA').exists_isMaxOn
    (Set.nonempty_Icc.mpr hx1.le) isCompact_Icc
  rw [isMaxOn_iff] at htmax
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (if t < 1 then min (A' t / A t) (1 / t) else 1) := ⟨_, rfl⟩
  rw [← hKdef] at htmax
  have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
  have hK1 : 1 ≤ K := by
    have := htmax 1 ⟨hx1.le, le_rfl⟩
    simpa using this
  have hK0 : 0 < K := by linarith
  have hKt : K * t ≤ 1 := by
    by_cases h : t < 1
    · have : K ≤ 1 / t := by
        rw [hKdef, if_pos h]; exact min_le_right _ _
      rw [le_div_iff₀ ht0] at this; exact this
    · have : t = 1 := le_antisymm ht.2 (not_lt.mp h)
      rw [hKdef, if_neg h, this, mul_one]
  have htK : t ≤ 1 / K := by rw [le_div_iff₀ hK0]; linarith
  have hKA : t < 1 → K * A t ≤ A' t := by
    intro h
    have hAt : 0 < A t := lt_of_lt_of_le ht0 (hAu t ⟨ht0, h.le⟩)
    have : K ≤ A' t / A t := by
      rw [hKdef, if_pos h]; exact min_le_left _ _
    rw [le_div_iff₀ hAt] at this; exact this
  have hK1' : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK1
  have hle : ∀ w ∈ Set.Ico x (1 / K), A' w ≤ K * A w := by
    intro w hw
    have hw0 : 0 < w := lt_of_lt_of_le hx0 hw.1
    have hw1 : w < 1 := lt_of_lt_of_le hw.2 hK1'
    have hAw : 0 < A w := lt_of_lt_of_le hw0 (hAu w ⟨hw0, hw1.le⟩)
    have hmax := htmax w ⟨hw.1, hw1.le⟩
    have hwK : w * K < 1 := by
      have := hw.2
      rwa [lt_div_iff₀ hK0] at this
    have hinv : K < 1 / w := by rw [lt_div_iff₀ hw0]; linarith
    rw [if_pos hw1] at hmax
    by_contra hcon
    have hcon' : K * A w < A' w := not_le.mp hcon
    have h1 : K < A' w / A w := by rw [lt_div_iff₀ hAw]; linarith
    have := lt_min h1 hinv
    linarith
  -- (d) lower bound on A
  have hlow := icb_lower A A' x K hx0 hK1 hAu hAc hA' hle
  have hGi' : ∀ a b, a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 →
      IntervalIntegrable G MeasureTheory.volume a b :=
    fun a b ha hb => hGi.mono_set
      (by rw [Set.uIcc_of_le zero_le_one]; exact Set.uIcc_subset_Icc ha hb)
  -- (e) the integral over [x, t]
  have hhead : ∫ v in x..t, G v ≤ Q * (Real.exp (1 - K * x) - Real.exp (1 - K * t)) := by
    have hderiv : ∀ v ∈ Set.uIcc x t, HasDerivAt (fun v => -(Q * Real.exp (1 - K * v)))
        (Q * K * Real.exp (1 - K * v)) v := by
      intro v _
      have h1 : HasDerivAt (fun v => 1 - K * v) (-(K * 1)) v :=
        ((hasDerivAt_id v).const_mul K).const_sub 1
      have h2 := (h1.exp.const_mul Q).neg
      exact h2.congr_deriv (by ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hmono : ∫ v in x..t, G v ≤ ∫ v in x..t, Q * K * Real.exp (1 - K * v) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ht.1
        (hGi' x t ⟨hx0.le, hx1.le⟩ ⟨ht0.le, ht.2⟩)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro v hv
      have hv0 : 0 < v := lt_of_lt_of_le hx0 hv.1.le
      have hv1 : v < 1 := lt_of_lt_of_le hv.2 ht.2
      have h1 := hGA v ⟨hv0, hv1⟩
      have h2 := hlow v ⟨hv.1.le, hv.2.le.trans htK⟩
      have h3 : G v * Real.exp (K * v - 1) ≤ K * Q := by
        calc G v * Real.exp (K * v - 1) ≤ G v * (K * A v) := mul_le_mul_of_nonneg_left h2 (hG v)
          _ = K * (A v * G v) := by ring
          _ ≤ K * Q := mul_le_mul_of_nonneg_left h1 hK0.le
      have e : Real.exp (K * v - 1) * Real.exp (1 - K * v) = 1 := by
        rw [← Real.exp_add, show K * v - 1 + (1 - K * v) = 0 by ring, Real.exp_zero]
      have hp := Real.exp_pos (1 - K * v)
      calc G v = G v * Real.exp (K * v - 1) * Real.exp (1 - K * v) := by
            rw [mul_assoc, e, mul_one]
        _ ≤ K * Q * Real.exp (1 - K * v) := mul_le_mul_of_nonneg_right h3 hp.le
        _ = Q * K * Real.exp (1 - K * v) := by ring
    rw [hint] at hmono
    linarith
  -- (b) and (e) the integral over [t, 1]
  have htail : ∫ v in t..1, G v ≤ Q * (Real.exp (1 - K * t) - Real.exp (1 - K)) := by
    by_cases h : t < 1
    · have hAt : 0 < A t := lt_of_lt_of_le ht0 (hAu t ⟨ht0, h.le⟩)
      have hb : ∀ v ∈ Set.Icc t 1, G v + K * ∫ a in t..v, G a ≤ Q / A t := by
        intro v hv
        have h1 := hjoint t ⟨ht0, h⟩ v hv
        have hI : 0 ≤ ∫ a in t..v, G a :=
          intervalIntegral.integral_nonneg hv.1 (fun u _ => hG u)
        have h2 := hKA h
        rw [le_div_iff₀ hAt]
        nlinarith [mul_le_mul_of_nonneg_right h2 hI]
      have h1 := icb_tail G t K (Q / A t) h hK0 hG
        (hGi' t 1 ⟨ht0.le, ht.2⟩ ⟨zero_le_one, le_rfl⟩) hb
      have h2 := hlow t ⟨ht.1, htK⟩
      have h3 : Q / A t / K ≤ Q * Real.exp (1 - K * t) := by
        rw [div_div, div_le_iff₀ (mul_pos hAt hK0)]
        have e : Real.exp (1 - K * t) * Real.exp (K * t - 1) = 1 := by
          rw [← Real.exp_add, show 1 - K * t + (K * t - 1) = 0 by ring, Real.exp_zero]
        calc Q = Q * Real.exp (1 - K * t) * Real.exp (K * t - 1) := by
              rw [mul_assoc, e, mul_one]
          _ ≤ Q * Real.exp (1 - K * t) * (K * A t) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg hQ (Real.exp_pos _).le)
          _ = Q * Real.exp (1 - K * t) * (A t * K) := by ring
      have h4 : 0 ≤ 1 - Real.exp (-(K * (1 - t))) := by
        rw [sub_nonneg, Real.exp_le_one_iff]
        nlinarith
      have e2 : Real.exp (1 - K * t) * Real.exp (-(K * (1 - t))) = Real.exp (1 - K) := by
        rw [← Real.exp_add]; congr 1; ring
      calc ∫ v in t..1, G v ≤ Q / A t / K * (1 - Real.exp (-(K * (1 - t)))) := h1
        _ ≤ Q * Real.exp (1 - K * t) * (1 - Real.exp (-(K * (1 - t)))) :=
          mul_le_mul_of_nonneg_right h3 h4
        _ = Q * (Real.exp (1 - K * t) - Real.exp (1 - K)) := by rw [← e2]; ring
    · have : t = 1 := le_antisymm ht.2 (not_lt.mp h)
      rw [this]
      simp
  -- (f) combine
  have hsplit : ∫ v in x..1, G v = (∫ v in x..t, G v) + ∫ v in t..1, G v :=
    (intervalIntegral.integral_add_adjacent_intervals (hGi' x t ⟨hx0.le, hx1.le⟩ ⟨ht0.le, ht.2⟩)
      (hGi' t 1 ⟨ht0.le, ht.2⟩ ⟨zero_le_one, le_rfl⟩)).symm
  have hamgm := icb_amgm x K hx0 hx1
  calc ∫ v in x..1, G v = (∫ v in x..t, G v) + ∫ v in t..1, G v := hsplit
    _ ≤ Q * (Real.exp (1 - K * x) - Real.exp (1 - K * t))
        + Q * (Real.exp (1 - K * t) - Real.exp (1 - K)) := add_le_add hhead htail
    _ = Q * (Real.exp (1 - K * x) - Real.exp (1 - K)) := by ring
    _ ≤ Q * (Real.exp 1 * (1 - x) * x ^ (x / (1 - x))) := mul_le_mul_of_nonneg_left hamgm hQ
