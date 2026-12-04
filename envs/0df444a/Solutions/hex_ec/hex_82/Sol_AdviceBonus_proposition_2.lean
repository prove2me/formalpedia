-- Prove2me | solution 1 for AdviceBonus.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T21:19:54.199305+00:00
-- url     : https://prove2.me/submissions/13269e09-2114-4c83-94f4-4045288a8b69

import Mathlib
import Definitions.hex_7b.hex_f3.Def_AdviceBonus_Model
import Definitions.hex_0a.hex_51.Def_AdviceBonus_Equilibrium
import Definitions.hex_e5.hex_0a.Def_AdviceBonus_ClosedForms
import Theorems.hex_c5.hex_c6.Thm_AdviceBonus_lemma_2
import Theorems.hex_4b.hex_ad.Thm_AdviceBonus_lemma_3
import Theorems.hex_ea.hex_5f.Thm_AdviceBonus_lemma_4
import Theorems.hex_ee.hex_dc.Thm_AdviceBonus_lemma_5
import Theorems.hex_25.hex_04.Thm_AdviceBonus_eq_36

open AdviceBonus

private lemma clamp01_of_mem_Icc {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 1) : clamp01 t = t := by
  unfold clamp01
  rw [min_eq_right h.2, max_eq_right h.1]

private lemma clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clamp01
  exact ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 t)⟩

private lemma G_hasDerivWithinAt (D : Dist) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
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
  fun _ hq => (G_hasDerivWithinAt D hq).continuousWithinAt

private lemma G_half (D : Dist) : D.G (1 / 2) = 1 / 2 := by
  have h := D.symm (1 / 2) (by norm_num)
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1] at h
  change cdf D.g (1 / 2) = 1 / 2
  linarith

private lemma G_pos_of_pos (D : Dist) {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) : 0 < D.G q := by
  unfold Dist.G cdf
  apply intervalIntegral.integral_pos hq.1
  · exact D.continuousOn.mono (Set.Icc_subset_Icc le_rfl hq.2)
  · intro x hx
    exact (D.pos x ⟨hx.1.le, hx.2.trans hq.2⟩).le
  · exact ⟨q, ⟨hq.1.le, le_rfl⟩, D.pos q ⟨hq.1.le, hq.2⟩⟩

private lemma integral_G_symm_interval (D : Dist) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫ q in a..(1 - a), D.G q = 1 / 2 - a := by
  have h1a : 1 - a ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hcont := G_continuousOn D
  have hsub : Set.uIcc a (1 - a) ⊆ Set.Icc 0 1 := Set.uIcc_subset_Icc ha h1a
  have hi1 : IntervalIntegrable D.G MeasureTheory.volume a (1 - a) :=
    (hcont.mono hsub).intervalIntegrable
  have hi2 : IntervalIntegrable (fun q => D.G (1 - q)) MeasureTheory.volume a (1 - a) := by
    refine ContinuousOn.intervalIntegrable ?_
    exact hcont.comp (continuousOn_const.sub continuousOn_id)
      (fun q hq => ⟨by linarith [(hsub hq).2], by linarith [(hsub hq).1]⟩)
  have hsym : ∫ q in a..(1 - a), D.G (1 - q) = ∫ q in a..(1 - a), D.G q := by
    have h := intervalIntegral.integral_comp_sub_left (fun x => D.G x) (1 : ℝ) (a := a) (b := 1 - a)
    have h1 : (1 : ℝ) - (1 - a) = a := by ring
    rw [h1] at h
    exact h
  have hsum : (∫ q in a..(1 - a), D.G q) + (∫ q in a..(1 - a), D.G (1 - q)) =
      ∫ _ in a..(1 - a), (1 : ℝ) := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    apply intervalIntegral.integral_congr
    intro q hq
    have h := D.symm q (hsub hq)
    change D.G q + D.G (1 - q) = 1
    change cdf D.g q = 1 - cdf D.g (1 - q) at h
    unfold Dist.G
    linarith
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hsum
  linarith

theorem solution (D : Dist) (p c qbar : ℝ) (hq : qbar ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hfix : qbar = 1 / 2 - 2 * D.G qbar / D.g qbar) :
    (∀ w : ℝ, 0 < w → w < wStar D p c qbar →
      (∀ s : ℝ × ℝ, IsSymEq D p c w s → 0 < s.1 → 0 < s.2 → s.2 < w →
        s = (p - c - 2 * w * H D qbar, 4 * D.G qbar / D.g qbar * w)) ∧
      (FOCSufficient D p c w (p - c - 2 * w * H D qbar, 4 * D.G qbar / D.g qbar * w) →
        IsSymEq D p c w (p - c - 2 * w * H D qbar, 4 * D.G qbar / D.g qbar * w)) ∧
      0 < p - c - 2 * w * H D qbar ∧ 0 < 4 * D.G qbar / D.g qbar * w ∧
      q1 D w (p - c - 2 * w * H D qbar, 4 * D.G qbar / D.g qbar * w)
          (p - c - 2 * w * H D qbar, 4 * D.G qbar / D.g qbar * w) = 1 / 2 ∧
      q2A w (p - c - 2 * w * H D qbar, 4 * D.G qbar / D.g qbar * w)
          (p - c - 2 * w * H D qbar, 4 * D.G qbar / D.g qbar * w) = qbar ∧
      q2B w (p - c - 2 * w * H D qbar, 4 * D.G qbar / D.g qbar * w)
          (p - c - 2 * w * H D qbar, 4 * D.G qbar / D.g qbar * w) = 1 - qbar) ∧
    StrictAntiOn (fun w => p - c - 2 * w * H D qbar) (Set.Ioo 0 (wStar D p c qbar)) ∧
    StrictMonoOn (fun w => 4 * D.G qbar / D.g qbar * w) (Set.Ioo 0 (wStar D p c qbar)) := by
  have hq_ioo1 : qbar ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq.1, by linarith [hq.2]⟩
  have hq_icc : qbar ∈ Set.Icc (0 : ℝ) 1 := ⟨hq_ioo1.1.le, hq_ioo1.2.le⟩
  have hGq_pos : 0 < D.G qbar := G_pos_of_pos D ⟨hq_ioo1.1, hq_ioo1.2.le⟩
  have hgq_pos : 0 < D.g qbar := D.pos qbar hq_icc
  have hghalf_pos : 0 < D.g (1 / 2) := D.pos (1 / 2) (by norm_num)
  have hden_pos : 0 < 4 * D.g (1 / 2) * (1 - D.G qbar) ^ 2 + D.g qbar := by
    have hsq : 0 ≤ 4 * D.g (1 / 2) * (1 - D.G qbar) ^ 2 := by positivity
    linarith
  have hH_pos : 0 < H D qbar := by
    unfold H
    exact add_pos (div_pos hGq_pos hgq_pos) (div_pos one_pos hden_pos)
  have hratio_pos : 0 < 4 * D.G qbar / D.g qbar :=
    div_pos (by linarith) hgq_pos
  have hlem3 := AdviceBonus.lemma_3 D
  refine ⟨?_, ?_, ?_⟩
  · intro w hw hw_lt
    set fStar := p - c - 2 * w * H D qbar
    set bStar := 4 * D.G qbar / D.g qbar * w
    have hfStar_pos : 0 < fStar := by
      unfold wStar at hw_lt
      have hmul : w * (2 * H D qbar) < p - c := (lt_div_iff₀ (by linarith)).mp hw_lt
      simp only [fStar]
      linarith
    have hbStar_pos : 0 < bStar := mul_pos hratio_pos hw
    have hbStar_eq : bStar = (1 - 2 * qbar) * w := by
      have h2 : 2 * D.G qbar / D.g qbar = 1 / 2 - qbar := by linarith
      simp only [bStar]
      have h4 : 4 * D.G qbar / D.g qbar = 2 * (2 * D.G qbar / D.g qbar) := by ring
      rw [h4, h2]; ring
    have hbStar_lt_w : bStar < w := by
      rw [hbStar_eq]
      nlinarith [hq.1, hw]
    have hq2A_eq : q2A w (fStar, bStar) (fStar, bStar) = qbar := by
      unfold q2A
      have hinner : 1 / 2 - (fStar - fStar + bStar) / (2 * w) = qbar := by
        rw [hbStar_eq]
        field_simp [hw.ne']
        ring
      rw [hinner, clamp01_of_mem_Icc hq_icc]
    have hq2B_eq : q2B w (fStar, bStar) (fStar, bStar) = 1 - qbar := by
      unfold q2B
      have hinner : 1 / 2 - (fStar - fStar - bStar) / (2 * w) = 1 - qbar := by
        rw [hbStar_eq]
        field_simp [hw.ne']
        ring
      rw [hinner, clamp01_of_mem_Icc ⟨by linarith [hq_icc.2], by linarith [hq_icc.1]⟩]
    have hq1_eq : q1 D w (fStar, bStar) (fStar, bStar) = 1 / 2 := by
      have hA_ioo : q2A w (fStar, bStar) (fStar, bStar) ∈ Set.Ioo (0 : ℝ) 1 := by
        rwa [hq2A_eq]
      have hB_ioo : q2B w (fStar, bStar) (fStar, bStar) ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [hq2B_eq]; exact ⟨by linarith [hq_ioo1.2], by linarith [hq_ioo1.1]⟩
      rw [AdviceBonus.lemma_5 D w hw (fStar, bStar) (fStar, bStar) hA_ioo hB_ioo,
        hq2A_eq, hq2B_eq, integral_G_symm_interval D hq_icc]
      ring
    refine ⟨?_, ?_, hfStar_pos, hbStar_pos, hq1_eq, hq2A_eq, hq2B_eq⟩
    · -- Clause 1: uniqueness
      intro s heq hs1 hs2 hs2w
      rcases s with ⟨f, b⟩
      dsimp only at hs1 hs2 hs2w ⊢
      have h3part := hlem3.2 p c w hw f b heq hs1 hs2 hs2w
      have huniq : q2A w (f, b) (f, b) = qbar := by
        obtain ⟨q₀, _, hq₀_uniq⟩ := hlem3.1
        have h1 : q2A w (f, b) (f, b) = q₀ := hq₀_uniq _ ⟨h3part.1, h3part.2.1⟩
        have h2 : qbar = q₀ := hq₀_uniq qbar ⟨hq, hfix⟩
        rw [h1, h2]
      have hb_eq := AdviceBonus.lemma_2 D p c w hw f b heq hs1 hs2 hs2w
      have hf_eq := AdviceBonus.lemma_4 D p c w hw f b heq hs1 hs2 hs2w
      rw [huniq] at hb_eq hf_eq
      exact Prod.ext hf_eq hb_eq
    · -- Clause 2: existence under FOCSufficient
      intro hfoc
      have hsX : (fStar, bStar) ∈ X := ⟨hfStar_pos.le, by linarith⟩
      have h36 := AdviceBonus.eq_36 D w hw fStar bStar hbStar_pos hbStar_lt_w
      dsimp only at h36
      rcases h36 with ⟨hpr1_fA, hpr1_bA, hprA2_fA, hprA2_bA,
        hpr1_fB, hpr1_bB, hprB2_fB, hprB2_bB, _⟩
      rw [hq2A_eq] at hpr1_bA hprA2_fA hprA2_bA hpr1_bB hprB2_fB hprB2_bB
      set dPr2f := (4 * D.g (1 / 2) * (1 - D.G qbar) ^ 2 + D.g qbar) / (4 * w)
      set dPr2b := (2 * D.g (1 / 2) * (1 - D.G qbar) ^ 2 + D.g qbar) / (4 * w)
      have hG1q : D.G (1 - qbar) = 1 - D.G qbar := by
        have h := D.symm qbar hq_icc
        change cdf D.g qbar = 1 - cdf D.g (1 - qbar) at h
        unfold Dist.G
        linarith
      have hprA2_val : prA2 D w (fStar, bStar) (fStar, bStar) = (1 - D.G qbar) / 2 := by
        unfold prA2
        rw [hq1_eq, hq2A_eq, G_half]; ring
      have hprB2_val : prB2 D w (fStar, bStar) (fStar, bStar) = (1 - D.G qbar) / 2 := by
        unfold prB2
        rw [hq1_eq, hq2B_eq, G_half, hG1q]; ring
      have hpr1_val : pr1 D w (fStar, bStar) (fStar, bStar) = D.G qbar := by
        unfold pr1
        rw [hq1_eq, hq2A_eq, hq2B_eq, G_half, hG1q]; ring
      have hsalesA_val : salesA D w (fStar, bStar) (fStar, bStar) = 1 := by
        unfold salesA; rw [hpr1_val, hprA2_val]; ring
      have hsalesB_val : salesB D w (fStar, bStar) (fStar, bStar) = 1 := by
        unfold salesB; rw [hpr1_val, hprB2_val]; ring
      have hw_ne : w ≠ 0 := hw.ne'
      have hgq_ne : D.g qbar ≠ 0 := hgq_pos.ne'
      have hden_ne : 4 * D.g (1 / 2) * (1 - D.G qbar) ^ 2 + D.g qbar ≠ 0 := hden_pos.ne'
      have hzero_f : (0 + 2 * dPr2f) * (p - c - fStar) + 1 * (-1) - dPr2f * bStar = 0 := by
        simp only [fStar, bStar, dPr2f, H]
        field_simp [hw_ne, hgq_ne, hden_ne]
        ring
      have hzero_b : (-(D.g qbar / (4 * w)) + 2 * dPr2b) * (p - c - fStar) -
          (dPr2b * bStar + (1 - D.G qbar) / 2 * 1) = 0 := by
        simp only [fStar, bStar, dPr2b, H]
        field_simp [hw_ne, hgq_ne, hden_ne]
        ring
      have hprofA_f : HasDerivAt (fun x => profitA D p c w (x, bStar) (fStar, bStar)) 0 fStar := by
        have hsales := hpr1_fA.add (hprA2_fA.const_mul 2)
        have h1 := hsales.mul ((hasDerivAt_id fStar).const_sub (p - c))
        have h2 := hprA2_fA.mul_const bStar
        exact (h1.sub h2).congr_deriv (by
          change (0 + 2 * dPr2f) * (p - c - fStar) +
            salesA D w (fStar, bStar) (fStar, bStar) * (-1) - dPr2f * bStar = 0
          rw [hsalesA_val]
          exact hzero_f)
      have hprofA_b : HasDerivAt (fun y => profitA D p c w (fStar, y) (fStar, bStar)) 0 bStar := by
        have hsales := hpr1_bA.add (hprA2_bA.const_mul 2)
        have h1 := hsales.mul_const (p - c - fStar)
        have h2 := hprA2_bA.mul (hasDerivAt_id bStar)
        exact (h1.sub h2).congr_deriv (by
          change (-(D.g qbar / (4 * w)) + 2 * dPr2b) * (p - c - fStar) -
            (dPr2b * bStar + prA2 D w (fStar, bStar) (fStar, bStar) * 1) = 0
          rw [hprA2_val]
          exact hzero_b)
      have hprofB_f : HasDerivAt (fun x => profitB D p c w (fStar, bStar) (x, bStar)) 0 fStar := by
        have hsales := hpr1_fB.add (hprB2_fB.const_mul 2)
        have h1 := hsales.mul ((hasDerivAt_id fStar).const_sub (p - c))
        have h2 := hprB2_fB.mul_const bStar
        exact (h1.sub h2).congr_deriv (by
          change (0 + 2 * dPr2f) * (p - c - fStar) +
            salesB D w (fStar, bStar) (fStar, bStar) * (-1) - dPr2f * bStar = 0
          rw [hsalesB_val]
          exact hzero_f)
      have hprofB_b : HasDerivAt (fun y => profitB D p c w (fStar, bStar) (fStar, y)) 0 bStar := by
        have hsales := hpr1_bB.add (hprB2_bB.const_mul 2)
        have h1 := hsales.mul_const (p - c - fStar)
        have h2 := hprB2_bB.mul (hasDerivAt_id bStar)
        exact (h1.sub h2).congr_deriv (by
          change (-(D.g qbar / (4 * w)) + 2 * dPr2b) * (p - c - fStar) -
            (dPr2b * bStar + prB2 D w (fStar, bStar) (fStar, bStar) * 1) = 0
          rw [hprB2_val]
          exact hzero_b)
      have hq1_ioo : q1 D w (fStar, bStar) (fStar, bStar) ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [hq1_eq]; norm_num
      have hq2A_ioo : q2A w (fStar, bStar) (fStar, bStar) ∈ Set.Ioo (0 : ℝ) 1 := by
        rwa [hq2A_eq]
      have hq2B_ioo : q2B w (fStar, bStar) (fStar, bStar) ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [hq2B_eq]; exact ⟨by linarith [hq_ioo1.2], by linarith [hq_ioo1.1]⟩
      have hspec := hfoc (fStar, bStar) hfStar_pos (by linarith)
      exact ⟨hsX,
        fun y₁ => hspec.1 hq1_ioo hq2A_ioo hq2B_ioo hprofA_f hprofA_b y₁.1 y₁.2,
        fun y₂ => hspec.2 hq1_ioo hq2A_ioo hq2B_ioo hprofB_f hprofB_b y₂.1 y₂.2⟩
  · -- StrictAntiOn f*
    intro w₁ _ w₂ _ hlt
    dsimp only
    nlinarith [hH_pos]
  · -- StrictMonoOn b*
    intro w₁ _ w₂ _ hlt
    dsimp only
    exact mul_lt_mul_of_pos_left hlt hratio_pos
