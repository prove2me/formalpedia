-- Prove2me | solution 1 for AdviceBonus.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T21:18:11.723466+00:00
-- url     : https://prove2.me/submissions/73828de3-9a81-467d-95d6-122a24725098

import Mathlib
import Definitions.hex_7b.hex_f3.Def_AdviceBonus_Model

open AdviceBonus

private lemma clamp01_eq_self_of_mem_Ioo {t : ℝ} (h : clamp01 t ∈ Set.Ioo (0 : ℝ) 1) :
    t = clamp01 t := by
  unfold clamp01 at h ⊢
  have hmin_pos : 0 < min 1 t := by
    by_contra hc
    push Not at hc
    rw [max_eq_left hc] at h
    exact lt_irrefl 0 h.1
  have hmax : max 0 (min 1 t) = min 1 t := max_eq_right hmin_pos.le
  rw [hmax] at h ⊢
  have ht1 : t < 1 := by
    by_contra hc
    push Not at hc
    rw [min_eq_left hc] at h
    exact lt_irrefl 1 h.2
  rw [min_eq_right ht1.le]

private lemma clamp01_of_mem_Icc {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 1) : clamp01 t = t := by
  unfold clamp01
  rw [min_eq_right h.2, max_eq_right h.1]

private lemma clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clamp01
  exact ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 t)⟩

private lemma G_zero (D : Dist) : D.G 0 = 0 := by
  simp [Dist.G, cdf]

private lemma G_one (D : Dist) : D.G 1 = 1 := by
  have h := D.symm 0 ⟨le_rfl, zero_le_one⟩
  simp only [cdf, intervalIntegral.integral_same, sub_zero] at h
  change ∫ x in (0 : ℝ)..1, D.g x = 1
  linarith

private lemma hasDerivWithinAt_G (D : Dist) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt D.G (D.g q) (Set.Icc 0 1) q := by
  let gExt : ℝ → ℝ := fun x => D.g (clamp01 x)
  have hgExt_cont : Continuous gExt :=
    D.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      clamp01_mem_Icc
  have hd : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, gExt t) (gExt q) q :=
    intervalIntegral.integral_hasDerivAt_right
      (hgExt_cont.intervalIntegrable 0 q)
      (hgExt_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds q))
      hgExt_cont.continuousAt
  have hwd : HasDerivWithinAt (fun x => ∫ t in (0 : ℝ)..x, gExt t) (D.g q) (Set.Icc 0 1) q := by
    have hq_eq : gExt q = D.g q := by simp [gExt, clamp01_of_mem_Icc hq]
    rw [← hq_eq]
    exact hd.hasDerivWithinAt
  have heq : ∀ x ∈ Set.Icc (0 : ℝ) 1, D.G x = ∫ t in (0 : ℝ)..x, gExt t := by
    intro x hx
    unfold Dist.G cdf
    apply intervalIntegral.integral_congr
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx ht
    simp [gExt, clamp01_of_mem_Icc ht_icc]
  exact hwd.congr heq (heq q hq)

private lemma G_continuousOn (D : Dist) : ContinuousOn D.G (Set.Icc 0 1) :=
  fun _ hq => (hasDerivWithinAt_G D hq).continuousWithinAt

private lemma G_nonneg (D : Dist) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ D.G q := by
  unfold Dist.G cdf
  apply intervalIntegral.integral_nonneg hq.1
  intro x hx
  exact (D.pos x ⟨hx.1, hx.2.trans hq.2⟩).le

private lemma G_le_one (D : Dist) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : D.G q ≤ 1 := by
  have hsym := D.symm q hq
  have h1q : 1 - q ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hnn : 0 ≤ D.G (1 - q) := G_nonneg D h1q
  change cdf D.g q ≤ 1
  rw [hsym]
  change 1 - D.G (1 - q) ≤ 1
  linarith

private lemma integral_G_zero_one (D : Dist) : ∫ q in (0 : ℝ)..1, D.G q = 1 / 2 := by
  have hcont : ContinuousOn D.G (Set.Icc 0 1) := G_continuousOn D
  have hi : IntervalIntegrable D.G MeasureTheory.volume 0 1 :=
    (hcont.mono (by simp)).intervalIntegrable
  have hsym : ∫ q in (0 : ℝ)..1, D.G (1 - q) = ∫ q in (0 : ℝ)..1, D.G q := by
    have h := intervalIntegral.integral_comp_sub_left (fun x => D.G x) (1 : ℝ) (a := 0) (b := 1)
    rw [sub_zero, sub_self] at h
    exact h
  have hsum : (∫ q in (0 : ℝ)..1, D.G q) + ∫ q in (0 : ℝ)..1, D.G (1 - q) =
      ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
    have hi2 : IntervalIntegrable (fun q => D.G (1 - q)) MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact hcont.comp (continuousOn_const.sub continuousOn_id)
        (fun q hq => ⟨by linarith [hq.2], by linarith [hq.1]⟩)
    rw [← intervalIntegral.integral_add hi hi2]
    apply intervalIntegral.integral_congr
    intro q hq
    rw [Set.uIcc_of_le zero_le_one] at hq
    have h := D.symm q hq
    change D.G q + D.G (1 - q) = 1
    change cdf D.g q = 1 - cdf D.g (1 - q) at h
    unfold Dist.G
    linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hsum
  linarith

private lemma ibp_linear_G (D : Dist) (c d u v : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    ∫ q in u..v, (c * q + d) * D.g q =
      (c * v + d) * D.G v - (c * u + d) * D.G u - c * ∫ q in u..v, D.G q := by
  have hsub : Set.uIcc u v ⊆ Set.Icc 0 1 := Set.uIcc_subset_Icc hu hv
  have h1 : ∀ x ∈ Set.uIcc u v,
      HasDerivWithinAt (fun q => c * q + d) c (Set.uIcc u v) x := by
    intro x _
    have h := (((hasDerivAt_id x).const_mul c).add_const d).hasDerivWithinAt (s := Set.uIcc u v)
    simpa only [mul_one, id_eq] using h
  have h2 : ∀ x ∈ Set.uIcc u v,
      HasDerivWithinAt D.G (D.g x) (Set.uIcc u v) x := fun x hx =>
    (hasDerivWithinAt_G D (hsub hx)).mono hsub
  have hi1 : IntervalIntegrable (fun _ => c) MeasureTheory.volume u v :=
    intervalIntegrable_const
  have hi2 : IntervalIntegrable D.g MeasureTheory.volume u v :=
    (D.continuousOn.mono hsub).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := fun q => c * q + d) (v := D.G) (u' := fun _ => c) (v' := D.g)
    (a := u) (b := v) h1 h2 hi1 hi2
  rw [hibp, intervalIntegral.integral_const_mul]

private lemma integral_one_sub_two_q_g (D : Dist) :
    ∫ q in (0 : ℝ)..1, (1 - 2 * q) * D.g q = 0 := by
  have h := ibp_linear_G D (-2) 1 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hcongr : ∫ q in (0 : ℝ)..1, (1 - 2 * q) * D.g q =
      ∫ q in (0 : ℝ)..1, ((-2) * q + 1) * D.g q := by
    apply intervalIntegral.integral_congr
    intro q _; ring
  rw [hcongr, h, G_zero, G_one, integral_G_zero_one]
  ring

private lemma integral_g_zero_one (D : Dist) : ∫ q in (0 : ℝ)..1, D.g q = 1 := G_one D

theorem solution (D : Dist) (w : ℝ) (hw : 0 < w) (sA sB : ℝ × ℝ)
    (hA : q2A w sA sB ∈ Set.Ioo (0 : ℝ) 1) (hB : q2B w sA sB ∈ Set.Ioo (0 : ℝ) 1) :
    q1 D w sA sB = q2A w sA sB + ∫ q in q2A w sA sB..q2B w sA sB, D.G q := by
  set a := q2A w sA sB
  set b := q2B w sA sB
  have ha_icc : a ∈ Set.Icc (0 : ℝ) 1 := ⟨hA.1.le, hA.2.le⟩
  have hb_icc : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hB.1.le, hB.2.le⟩
  have ha_eq : 1 / 2 - (sA.1 - sB.1 + sA.2) / (2 * w) = a :=
    clamp01_eq_self_of_mem_Ioo hA
  have hb_eq : 1 / 2 - (sA.1 - sB.1 - sB.2) / (2 * w) = b :=
    clamp01_eq_self_of_mem_Ioo hB
  have hsA2 : sA.1 + sA.2 = sB.1 + (1 - 2 * a) * w := by
    have hmul : (1 / 2 - (sA.1 - sB.1 + sA.2) / (2 * w)) * (2 * w) = a * (2 * w) :=
      congrArg (· * (2 * w)) ha_eq
    have hdiv : (sA.1 - sB.1 + sA.2) / (2 * w) * (2 * w) = sA.1 - sB.1 + sA.2 :=
      div_mul_cancel₀ _ (by linarith)
    linarith
  have hsB2 : sB.1 + sB.2 = sA.1 + (2 * b - 1) * w := by
    have hmul : (1 / 2 - (sA.1 - sB.1 - sB.2) / (2 * w)) * (2 * w) = b * (2 * w) :=
      congrArg (· * (2 * w)) hb_eq
    have hdiv : (sA.1 - sB.1 - sB.2) / (2 * w) * (2 * w) = sA.1 - sB.1 - sB.2 :=
      div_mul_cancel₀ _ (by linarith)
    linarith
  have hi_lin : ∀ c d u v, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun q => (c * q + d) * D.g q) MeasureTheory.volume u v := by
    intro c d u v hu hv
    refine ContinuousOn.intervalIntegrable ?_
    exact ((continuousOn_const.mul continuousOn_id).add continuousOn_const).mul
      (D.continuousOn.mono (Set.uIcc_subset_Icc hu hv))
  -- Rewrite ZA
  have hZA : ZA D w sA sB =
      (∫ q in (0 : ℝ)..1, (sB.1 + (1 - q) * w) * D.g q) +
        2 * w * (1 - a - ∫ q in a..1, D.G q) := by
    unfold ZA
    have hrew1 : ∫ q in a..1, (sA.1 + sA.2 + q * w) * D.g q =
        (∫ q in a..1, (sB.1 + (1 - q) * w) * D.g q) +
          ∫ q in a..1, (2 * w * q + (-(2 * w * a))) * D.g q := by
      rw [← intervalIntegral.integral_add]
      · apply intervalIntegral.integral_congr
        intro q _
        rw [hsA2]; ring
      · have h := hi_lin (-w) (sB.1 + w) a 1 ha_icc ⟨zero_le_one, le_rfl⟩
        exact h.congr (fun q _ => by ring)
      · exact hi_lin (2 * w) (-(2 * w * a)) a 1 ha_icc ⟨zero_le_one, le_rfl⟩
    rw [hrew1, ← add_assoc]
    have hadj : (∫ q in (0 : ℝ)..a, (sB.1 + (1 - q) * w) * D.g q) +
        (∫ q in a..1, (sB.1 + (1 - q) * w) * D.g q) =
        ∫ q in (0 : ℝ)..1, (sB.1 + (1 - q) * w) * D.g q := by
      apply intervalIntegral.integral_add_adjacent_intervals
      · exact (hi_lin (-w) (sB.1 + w) 0 a ⟨le_rfl, zero_le_one⟩ ha_icc).congr (fun q _ => by ring)
      · exact (hi_lin (-w) (sB.1 + w) a 1 ha_icc ⟨zero_le_one, le_rfl⟩).congr (fun q _ => by ring)
    rw [hadj]
    congr 1
    rw [ibp_linear_G D (2 * w) (-(2 * w * a)) a 1 ha_icc ⟨zero_le_one, le_rfl⟩, G_one]
    ring
  -- Rewrite ZB
  have hZB : ZB D w sA sB =
      (∫ q in (0 : ℝ)..1, (sA.1 + q * w) * D.g q) +
        2 * w * ∫ q in (0 : ℝ)..b, D.G q := by
    unfold ZB
    have hrew1 : ∫ q in (0 : ℝ)..b, (sB.1 + sB.2 + (1 - q) * w) * D.g q =
        (∫ q in (0 : ℝ)..b, (sA.1 + q * w) * D.g q) +
          ∫ q in (0 : ℝ)..b, ((-2 * w) * q + (2 * w * b)) * D.g q := by
      rw [← intervalIntegral.integral_add]
      · apply intervalIntegral.integral_congr
        intro q _
        rw [hsB2]; ring
      · exact (hi_lin w sA.1 0 b ⟨le_rfl, zero_le_one⟩ hb_icc).congr (fun q _ => by ring)
      · exact hi_lin (-2 * w) (2 * w * b) 0 b ⟨le_rfl, zero_le_one⟩ hb_icc
    rw [hrew1, add_right_comm]
    have hadj : (∫ q in (0 : ℝ)..b, (sA.1 + q * w) * D.g q) +
        (∫ q in b..1, (sA.1 + q * w) * D.g q) =
        ∫ q in (0 : ℝ)..1, (sA.1 + q * w) * D.g q := by
      apply intervalIntegral.integral_add_adjacent_intervals
      · exact (hi_lin w sA.1 0 b ⟨le_rfl, zero_le_one⟩ hb_icc).congr (fun q _ => by ring)
      · exact (hi_lin w sA.1 b 1 hb_icc ⟨zero_le_one, le_rfl⟩).congr (fun q _ => by ring)
    rw [hadj]
    congr 1
    rw [ibp_linear_G D (-2 * w) (2 * w * b) 0 b ⟨le_rfl, zero_le_one⟩ hb_icc, G_zero]
    ring
  -- Difference of the full-interval integrals
  have hdiff_full : (∫ q in (0 : ℝ)..1, (sB.1 + (1 - q) * w) * D.g q) -
      (∫ q in (0 : ℝ)..1, (sA.1 + q * w) * D.g q) = sB.1 - sA.1 := by
    rw [← intervalIntegral.integral_sub
      ((hi_lin (-w) (sB.1 + w) 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).congr (fun q _ => by ring))
      ((hi_lin w sA.1 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).congr (fun q _ => by ring))]
    have hsplit : ∫ q in (0 : ℝ)..1, ((sB.1 + (1 - q) * w) * D.g q - (sA.1 + q * w) * D.g q) =
        (sB.1 - sA.1) * (∫ q in (0 : ℝ)..1, D.g q) +
          w * (∫ q in (0 : ℝ)..1, (1 - 2 * q) * D.g q) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add]
      · apply intervalIntegral.integral_congr
        intro q _; ring
      · exact (hi_lin 0 (sB.1 - sA.1) 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).congr
          (fun q _ => by ring)
      · exact (hi_lin (-2 * w) w 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).congr
          (fun q _ => by ring)
    rw [hsplit, integral_g_zero_one, integral_one_sub_two_q_g]
    ring
  -- Combine the G integrals
  have hG_comb : (∫ q in a..1, D.G q) + (∫ q in (0 : ℝ)..b, D.G q) =
      1 / 2 + ∫ q in a..b, D.G q := by
    have hiG : ∀ u v, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
        IntervalIntegrable D.G MeasureTheory.volume u v := fun u v hu hv =>
      ((G_continuousOn D).mono (Set.uIcc_subset_Icc hu hv)).intervalIntegrable
    have h1 : (∫ q in (0 : ℝ)..a, D.G q) + (∫ q in a..1, D.G q) = 1 / 2 := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hiG 0 a ⟨le_rfl, zero_le_one⟩ ha_icc) (hiG a 1 ha_icc ⟨zero_le_one, le_rfl⟩),
        integral_G_zero_one]
    have h2 : (∫ q in (0 : ℝ)..a, D.G q) + (∫ q in a..b, D.G q) = ∫ q in (0 : ℝ)..b, D.G q :=
      intervalIntegral.integral_add_adjacent_intervals
        (hiG 0 a ⟨le_rfl, zero_le_one⟩ ha_icc) (hiG a b ha_icc hb_icc)
    linarith
  have hZ_diff : sA.1 - sB.1 + ZA D w sA sB - ZB D w sA sB =
      2 * w * (1 / 2 - a - ∫ q in a..b, D.G q) := by
    rw [hZA, hZB]
    have hrew : (∫ q in (0 : ℝ)..1, (sB.1 + (1 - q) * w) * D.g q) +
        2 * w * (1 - a - ∫ q in a..1, D.G q) -
        ((∫ q in (0 : ℝ)..1, (sA.1 + q * w) * D.g q) + 2 * w * ∫ q in (0 : ℝ)..b, D.G q) =
        ((∫ q in (0 : ℝ)..1, (sB.1 + (1 - q) * w) * D.g q) -
          (∫ q in (0 : ℝ)..1, (sA.1 + q * w) * D.g q)) +
        2 * w * (1 - a - ((∫ q in a..1, D.G q) + ∫ q in (0 : ℝ)..b, D.G q)) := by ring
    calc sA.1 - sB.1 + ((∫ q in (0 : ℝ)..1, (sB.1 + (1 - q) * w) * D.g q) +
            2 * w * (1 - a - ∫ q in a..1, D.G q)) -
            ((∫ q in (0 : ℝ)..1, (sA.1 + q * w) * D.g q) + 2 * w * ∫ q in (0 : ℝ)..b, D.G q)
        = sA.1 - sB.1 + (((∫ q in (0 : ℝ)..1, (sB.1 + (1 - q) * w) * D.g q) +
            2 * w * (1 - a - ∫ q in a..1, D.G q)) -
            ((∫ q in (0 : ℝ)..1, (sA.1 + q * w) * D.g q) + 2 * w * ∫ q in (0 : ℝ)..b, D.G q)) := by ring
      _ = sA.1 - sB.1 + ((sB.1 - sA.1) + 2 * w * (1 - a - (1 / 2 + ∫ q in a..b, D.G q))) := by
            rw [hrew, hdiff_full, hG_comb]
      _ = 2 * w * (1 / 2 - a - ∫ q in a..b, D.G q) := by ring
  -- Show the inner expression lies in [0, 1]
  have hval_eq : 1 / 2 - (sA.1 - sB.1 + ZA D w sA sB - ZB D w sA sB) / (2 * w) =
      a + ∫ q in a..b, D.G q := by
    rw [hZ_diff, mul_div_cancel_left₀ _ (by linarith)]
    ring
  have hmem : a + ∫ q in a..b, D.G q ∈ Set.Icc (0 : ℝ) 1 := by
    rcases le_total a b with hab | hba
    · have hnn : 0 ≤ ∫ q in a..b, D.G q :=
        intervalIntegral.integral_nonneg hab (fun q hq => G_nonneg D ⟨ha_icc.1.trans hq.1, hq.2.trans hb_icc.2⟩)
      have hle : ∫ q in a..b, D.G q ≤ b - a := by
        have h1 : ∫ q in a..b, D.G q ≤ ∫ _ in a..b, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hab
            (((G_continuousOn D).mono (Set.uIcc_subset_Icc ha_icc hb_icc)).intervalIntegrable)
            intervalIntegrable_const
            (fun q hq => G_le_one D ⟨ha_icc.1.trans hq.1, hq.2.trans hb_icc.2⟩)
        simpa using h1
      exact ⟨by linarith [ha_icc.1], by linarith [hb_icc.2]⟩
    · rw [intervalIntegral.integral_symm]
      have hnn : 0 ≤ ∫ q in b..a, D.G q :=
        intervalIntegral.integral_nonneg hba (fun q hq => G_nonneg D ⟨hb_icc.1.trans hq.1, hq.2.trans ha_icc.2⟩)
      have hle : ∫ q in b..a, D.G q ≤ a - b := by
        have h1 : ∫ q in b..a, D.G q ≤ ∫ _ in b..a, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hba
            (((G_continuousOn D).mono (Set.uIcc_subset_Icc hb_icc ha_icc)).intervalIntegrable)
            intervalIntegrable_const
            (fun q hq => G_le_one D ⟨hb_icc.1.trans hq.1, hq.2.trans ha_icc.2⟩)
        simpa using h1
      exact ⟨by linarith [hb_icc.1], by linarith [ha_icc.2]⟩
  unfold q1
  rw [hval_eq, clamp01_of_mem_Icc hmem]
