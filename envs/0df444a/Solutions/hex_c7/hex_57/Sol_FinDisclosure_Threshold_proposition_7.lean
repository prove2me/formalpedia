-- Prove2me | solution 1 for FinDisclosure.Threshold.proposition_7
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-18T10:03:10.209963+00:00
-- url     : https://prove2.me/submissions/966dd12f-f354-4251-b97e-1a1b595d1e19

import Definitions.hex_cc.hex_ba.Def_FinDisclosure_Threshold_Model

open MeasureTheory Set FinDisclosure.Threshold

private theorem finite_threshold_comp
    (F f0 m : ℝ → ℝ) (q t : ℝ) (hq : 0 < q) (ht : t ∈ Icc (0:ℝ) 1)
    (hFc : ContinuousOn F (Icc 0 1)) (hFm : MonotoneOn F (Icc 0 1))
    (hm : IntegrableOn m (Icc (0:ℝ) 1)) (hmt : IntegrableOn (thresholdDensity f0 q t) (Icc (0:ℝ) 1))
    (hm0 : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ m s ∧ q * m s ≤ f0 s)
    (hmass : ∫ s in (0:ℝ)..1, m s = 1)
    (htmass : ∫ s in (0:ℝ)..1, thresholdDensity f0 q t s = 1) :
    ∫ s in (0:ℝ)..1, F s * m s ≤ ∫ s in (0:ℝ)..1, F s * thresholdDensity f0 q t s := by
  let T := thresholdDensity f0 q t
  let a : ℝ := F t
  have h01 : (0:ℝ) ≤ 1 := by norm_num
  have hmi := (intervalIntegrable_iff_integrableOn_Icc_of_le h01).2 hm
  have hti := (intervalIntegrable_iff_integrableOn_Icc_of_le h01).2 hmt
  have hFm₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le h01).2
    (hm.continuousOn_mul hFc isCompact_Icc)
  have hFt₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le h01).2
    (hmt.continuousOn_mul hFc isCompact_Icc)
  have hM : ∀ s ∈ Icc (0:ℝ) 1, F s * m s - a * m s ≤ F s * T s - a * T s := by
    intro s hs
    rw [← sub_mul,← sub_mul]
    by_cases ht' : t ≤ s
    · have hpos : 0 ≤ F s-a := sub_nonneg.mpr (hFm ht hs ht')
      have hb : m s ≤ T s := by
        change m s ≤ thresholdDensity f0 q t s
        rw [thresholdDensity,if_pos ht']
        exact (le_div_iff₀ hq).2 (by simpa only [mul_comm] using (hm0 s hs).2)
      exact mul_le_mul_of_nonneg_left hb hpos
    · have hneg : F s-a ≤ 0 := sub_nonpos.mpr (hFm hs ht (le_of_not_ge ht'))
      change (F s-a)*m s ≤ (F s-a)*thresholdDensity f0 q t s
      rw [thresholdDensity,if_neg ht',mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hneg (hm0 s hs).1
  have h := intervalIntegral.integral_mono_on h01
    (hFm₁.sub (hmi.const_mul a)) (hFt₁.sub (hti.const_mul a)) hM
  rw [intervalIntegral.integral_sub hFm₁ (hmi.const_mul a),
    intervalIntegral.integral_sub hFt₁ (hti.const_mul a),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hmass,htmass] at h
  linarith

theorem solution (c f0 : ℝ → ℝ) (I B lam : ℝ) (hS : Standing c f0 I B lam)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (htq : ∫ s in t..1, f0 s = q) (hfeas : ∃ m : ℝ → ℝ, Feas30 c f0 I q m) :
    Feas30 c f0 I q (thresholdDensity f0 q t) ∧
      ∀ m : ℝ → ℝ, Feas30 c f0 I q m →
        obj c I B lam q m ≤ obj c I B lam q (thresholdDensity f0 q t) := by
  let J := Icc (0:ℝ) 1
  let T := thresholdDensity f0 q t
  have h01 : (0:ℝ) ≤ 1 := by norm_num
  have hf : IntegrableOn (fun s => f0 s/q) J :=
    (hS.f0_cont.div_const q).integrableOn_Icc
  have hT : IntegrableOn T J := by
    change Integrable T (volume.restrict J)
    have hi := hf.indicator (measurableSet_Ici (a:=t))
    have he : T = (Ici t).indicator (fun s => f0 s/q) := by
      funext s
      by_cases hh : t ≤ s <;> simp [T,thresholdDensity,hh]
    rwa [he]
  have hTbounds (s : ℝ) (hs : s ∈ J) : 0 ≤ T s ∧ q*T s ≤ f0 s := by
    have hn := hS.f0_nonneg s hs
    by_cases hh : t ≤ s
    · change 0 ≤ thresholdDensity f0 q t s ∧ q*thresholdDensity f0 q t s ≤ f0 s
      rw [thresholdDensity,if_pos hh]
      refine ⟨div_nonneg hn hq0.le,?_⟩
      rw [mul_div_cancel₀ (f0 s) hq0.ne']
    · change 0 ≤ thresholdDensity f0 q t s ∧ q*thresholdDensity f0 q t s ≤ f0 s
      rw [thresholdDensity,if_neg hh,mul_zero]
      exact ⟨le_rfl,hn⟩
  have h0t : IntervalIntegrable T volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
      (hT.mono_set (Icc_subset_Icc_right ht.2))
  have ht1 : IntervalIntegrable T volume t 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).2
      (hT.mono_set (Icc_subset_Icc_left ht.1))
  have ht0 : (∫ s in (0:ℝ)..t, T s) = 0 := by
    trans ∫ s in (0:ℝ)..t, (0:ℝ)
    · apply intervalIntegral.integral_congr_Ioo_of_le ht.1
      intro s hs
      change thresholdDensity f0 q t s = 0
      rw [thresholdDensity,if_neg (not_le_of_gt hs.2)]
    · simp
  have h1t : (∫ s in t..1, T s) = 1 := by
    trans ∫ s in t..1, f0 s/q
    · apply intervalIntegral.integral_congr_Ioo_of_le ht.2
      intro s hs
      change thresholdDensity f0 q t s = _
      rw [thresholdDensity,if_pos hs.1.le]
    · simp only [div_eq_mul_inv,intervalIntegral.integral_mul_const,htq,mul_inv_cancel₀ hq0.ne']
  have hTmass : (∫ s in (0:ℝ)..1, T s) = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h0t ht1,ht0,h1t,zero_add]
  obtain ⟨m0,hm0⟩ := hfeas
  have hc := finite_threshold_comp c f0 m0 q t hq0 ht hS.c_cont hS.c_mono hm0.1 hT hm0.2.1 hm0.2.2.1 hTmass
  refine ⟨⟨hT,hTbounds,hTmass,hm0.2.2.2.trans hc⟩,?_⟩
  intro m hm
  have hgc : ContinuousOn (gE c I B lam) J := by
    unfold gE
    exact ((continuousOn_id.sub hS.c_cont).add continuousOn_const).add
      (continuousOn_const.mul (hS.c_cont.sub continuousOn_const))
  have hgm : MonotoneOn (gE c I B lam) J := by
    intro a ha b hb hab
    have h₁ := hS.resid_mono ha hb hab
    have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_right (hS.c_mono ha hb hab) I) hS.lam_nonneg
    unfold gE
    linarith
  unfold obj
  exact mul_le_mul_of_nonneg_left
    (finite_threshold_comp (gE c I B lam) f0 m q t hq0 ht hgc hgm hm.1 hT hm.2.1 hm.2.2.1 hTmass)
    hq0.le
