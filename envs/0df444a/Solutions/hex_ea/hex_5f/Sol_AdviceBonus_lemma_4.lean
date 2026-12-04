-- Prove2me | solution 1 for AdviceBonus.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T21:22:45.944549+00:00
-- url     : https://prove2.me/submissions/1ae99aa3-6fe3-46c7-81d8-6b9cb767d3fe

import Mathlib
import Definitions.hex_7b.hex_f3.Def_AdviceBonus_Model
import Definitions.hex_0a.hex_51.Def_AdviceBonus_Equilibrium
import Definitions.hex_e5.hex_0a.Def_AdviceBonus_ClosedForms
import Theorems.hex_ee.hex_dc.Thm_AdviceBonus_lemma_5
import Theorems.hex_25.hex_04.Thm_AdviceBonus_eq_36
import Theorems.hex_c5.hex_c6.Thm_AdviceBonus_lemma_2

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

theorem solution (D : Dist) (p c w : ℝ) (hw : 0 < w) (f b : ℝ)
    (heq : IsSymEq D p c w (f, b)) (hf : 0 < f) (hb : 0 < b) (hbw : b < w) :
    f = p - c - 2 * w * H D (q2A w (f, b) (f, b)) := by
  have hlem2 := AdviceBonus.lemma_2 D p c w hw f b heq hf hb hbw
  rcases heq with ⟨_, hNash⟩
  have hmaxA : ∀ t ∈ X, profitA D p c w t (f, b) ≤ profitA D p c w (f, b) (f, b) :=
    fun t ht => hNash.1 ⟨t, ht⟩
  have hloc_f : IsLocalMax (fun x => profitA D p c w (x, b) (f, b)) f :=
    Filter.mem_of_superset (Ioi_mem_nhds hf) fun x hx =>
      hmaxA (x, b) ⟨(Set.mem_Ioi.mp hx).le, by dsimp only; linarith [Set.mem_Ioi.mp hx]⟩
  have h36 := AdviceBonus.eq_36 D w hw f b hb hbw
  dsimp only at h36
  rcases h36 with ⟨hpr1_f, _, hprA2_f, _, _, _, _, _, _⟩
  set a := q2A w (f, b) (f, b)
  set dPr2f := (4 * D.g (1 / 2) * (1 - D.G a) ^ 2 + D.g a) / (4 * w)
  have hsales_f : HasDerivAt (fun x => salesA D w (x, b) (f, b)) (2 * dPr2f) f :=
    (hpr1_f.add (hprA2_f.const_mul 2)).congr_deriv (by ring)
  have hprof_f : HasDerivAt (fun x => profitA D p c w (x, b) (f, b))
      ((2 * dPr2f) * (p - c - f) + salesA D w (f, b) (f, b) * (-1) - dPr2f * b) f := by
    have h1 := hsales_f.mul ((hasDerivAt_id f).const_sub (p - c))
    have h2 := hprA2_f.mul_const b
    exact (h1.sub h2).congr_deriv (by dsimp only [id_eq])
  have hfoc_f : (2 * dPr2f) * (p - c - f) + salesA D w (f, b) (f, b) * (-1) - dPr2f * b = 0 :=
    hloc_f.hasDerivAt_eq_zero hprof_f
  -- Compute salesA = 1 at the symmetric profile
  have hdiv_pos : 0 < b / (2 * w) := div_pos hb (by linarith)
  have hdiv_lt : b / (2 * w) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have ha_val : a = 1 / 2 - b / (2 * w) := by
    unfold a q2A
    rw [clamp01_of_mem_Icc (by simp only [sub_self, zero_add]; exact ⟨by linarith, by linarith⟩)]
    ring
  have ha_ioo : a ∈ Set.Ioo (0 : ℝ) 1 := by rw [ha_val]; exact ⟨by linarith, by linarith⟩
  have hq2B_val : q2B w (f, b) (f, b) = 1 - a := by
    unfold q2B
    rw [ha_val]
    have hmem : 1 / 2 - (f - f - b) / (2 * w) ∈ Set.Icc (0 : ℝ) 1 := by
      have heq' : 1 / 2 - (f - f - b) / (2 * w) = 1 / 2 + b / (2 * w) := by ring
      rw [heq']; exact ⟨by linarith, by linarith⟩
    rw [clamp01_of_mem_Icc hmem]
    ring
  have hq2B_ioo : q2B w (f, b) (f, b) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [hq2B_val]; exact ⟨by linarith [ha_ioo.2], by linarith [ha_ioo.1]⟩
  have hq1_val : q1 D w (f, b) (f, b) = 1 / 2 := by
    rw [AdviceBonus.lemma_5 D w hw (f, b) (f, b) ha_ioo hq2B_ioo, hq2B_val,
      integral_G_symm_interval D ⟨ha_ioo.1.le, ha_ioo.2.le⟩]
    ring
  have hG1a : D.G (1 - a) = 1 - D.G a := by
    have h := D.symm a ⟨ha_ioo.1.le, ha_ioo.2.le⟩
    change cdf D.g a = 1 - cdf D.g (1 - a) at h
    unfold Dist.G
    linarith
  have hsales_val : salesA D w (f, b) (f, b) = 1 := by
    unfold salesA pr1 prA2
    rw [hq1_val, hq2B_val, G_half, hG1a]
    change (1 / 2) * (1 - (1 - D.G a)) + (1 - 1 / 2) * D.G a +
      2 * ((1 - 1 / 2) * (1 - D.G a)) = 1
    ring
  have hga_pos : 0 < D.g a := D.pos a ⟨ha_ioo.1.le, ha_ioo.2.le⟩
  have hghalf_pos : 0 < D.g (1 / 2) := D.pos (1 / 2) (by norm_num)
  have hden_pos : 0 < 4 * D.g (1 / 2) * (1 - D.G a) ^ 2 + D.g a := by
    have hsq : 0 ≤ 4 * D.g (1 / 2) * (1 - D.G a) ^ 2 := by positivity
    linarith
  rw [hsales_val] at hfoc_f
  unfold H
  change f = p - c - 2 * w * (D.G a / D.g a + 1 / (4 * D.g (1 / 2) * (1 - D.G a) ^ 2 + D.g a))
  have hb_eq : b = 4 * D.G a / D.g a * w := hlem2
  rw [hb_eq] at hfoc_f
  dsimp only [dPr2f] at hfoc_f
  have hw_ne : w ≠ 0 := hw.ne'
  have hga_ne : D.g a ≠ 0 := hga_pos.ne'
  have hden_ne : 4 * D.g (1 / 2) * (1 - D.G a) ^ 2 + D.g a ≠ 0 := hden_pos.ne'
  field_simp [hw_ne, hga_ne, hden_ne] at hfoc_f ⊢
  nlinarith [hden_pos, hga_pos, hw]
