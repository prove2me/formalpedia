-- Prove2me | solution 1 for DaviesMFHeis.proposition_D_9
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T00:48:19.744979+00:00
-- url     : https://prove2.me/submissions/c58be97f-17ba-4582-9116-b7f7a939a944

/- Adapted from the Apache-2.0 Formal Papers formalization of arXiv:2607.21798v1. -/
import Theorems.hex_1f.hex_e2.Thm_DaviesMFHeis_lemma_D_4

open Set DaviesMFHeis
open scoped Topology ContDiff
namespace DaviesPortAux
noncomputable def spinFreeEnergy (β x : ℝ) : ℝ :=
  -β / 4 * x ^ 2 - Real.binEntropy ((1 + x) / 2)
/-- The explicit definition, including both endpoint values of binary entropy. -/
theorem spinFreeEnergy_def (β x : ℝ) :
    spinFreeEnergy β x = -β / 4 * x ^ 2 - Real.binEntropy ((1 + x) / 2) := rfl

/-- The free energy remains continuous at maximal spin. -/
theorem continuous_spinFreeEnergy (β : ℝ) : Continuous (spinFreeEnergy β) := by
  unfold spinFreeEnergy
  fun_prop

private theorem spinFreeEnergy_deriv_log (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (spinFreeEnergy β)
      (-β / 2 * x + (Real.log (1 + x) - Real.log (1 - x)) / 2) x := by
  have hplus : 0 < 1 + x := by linarith [hx.1]
  have hminus : 0 < 1 - x := by linarith [hx.2]
  have hp0 : (1 + x) / 2 ≠ 0 := by positivity
  have hp1 : (1 + x) / 2 ≠ 1 := by linarith
  have h := (((hasDerivAt_id x).pow 2).const_mul (-β / 4)).sub
    ((Real.hasDerivAt_binEntropy hp0 hp1).comp x (((hasDerivAt_id x).const_add 1).div_const 2))
  convert h using 1 <;> try rfl
  rw [show 1 - (1 + x) / 2 = (1 - x) / 2 by ring]
  rw [Real.log_div hplus.ne' (by norm_num), Real.log_div hminus.ne' (by norm_num)]
  simp
  ring

/-- First derivative in Appendix D.3. -/
theorem deriv_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    deriv (spinFreeEnergy β) x = -β / 2 * x + Real.artanh x := by
  rw [(spinFreeEnergy_deriv_log β hx).deriv, Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩,
    Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
  ring

private theorem spinFreeEnergy_deriv2_at (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (deriv (spinFreeEnergy β)) (-β / 2 + 1 / (1 - x ^ 2)) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have hd : 0 < 1 - x ^ 2 := by nlinarith [mul_pos hp hm]
  have h := ((hasDerivAt_id x).const_mul (-β / 2)).add
    (((((hasDerivAt_id x).const_add 1).log hp.ne').sub
      (((hasDerivAt_id x).const_sub 1).log hm.ne')).div_const 2)
  have heq : deriv (spinFreeEnergy β) =ᶠ[𝓝 x] fun y =>
      -β / 2 * y + (Real.log (1 + y) - Real.log (1 - y)) / 2 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (spinFreeEnergy_deriv_log β hy).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  convert h using 1
  · rfl
  · simp only [id_eq, mul_one]
    field_simp
    ring

/-- Second derivative in Appendix D.3. -/
theorem deriv2_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    iteratedDeriv 2 (spinFreeEnergy β) x = -β / 2 + 1 / (1 - x ^ 2) := by
  simpa [iteratedDeriv_succ] using (spinFreeEnergy_deriv2_at β hx).deriv

private theorem spinFreeEnergy_deriv3_at (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (iteratedDeriv 2 (spinFreeEnergy β)) (2 * x / (1 - x ^ 2) ^ 2) x := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have hd : 0 < 1 - x ^ 2 := by nlinarith [mul_pos hp hm]
  have h := (((((hasDerivAt_id x).pow 2).const_sub 1).inv hd.ne').const_add (-β / 2))
  have heq : iteratedDeriv 2 (spinFreeEnergy β) =ᶠ[𝓝 x]
      fun y => -β / 2 + (1 - y ^ 2)⁻¹ := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using
      by simpa [one_div] using deriv2_spinFreeEnergy β hy
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  convert h using 1
  · rfl
  · simp

/-- Third derivative in Appendix D.3. -/
theorem deriv3_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    iteratedDeriv 3 (spinFreeEnergy β) x = 2 * x / (1 - x ^ 2) ^ 2 := by
  simpa only [iteratedDeriv_succ] using (spinFreeEnergy_deriv3_at β hx).deriv

/-- Fourth derivative in Appendix D.3. -/
theorem deriv4_spinFreeEnergy (β : ℝ) {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    iteratedDeriv 4 (spinFreeEnergy β) x = 2 * (3 * x ^ 2 + 1) / (1 - x ^ 2) ^ 3 := by
  have hp : 0 < 1 + x := by linarith [hx.1]
  have hm : 0 < 1 - x := by linarith [hx.2]
  have hd : 0 < 1 - x ^ 2 := by nlinarith [mul_pos hp hm]
  have h := ((hasDerivAt_id x).const_mul 2).div
    ((((hasDerivAt_id x).pow 2).const_sub 1).pow 2) (pow_ne_zero _ hd.ne')
  have heq : iteratedDeriv 3 (spinFreeEnergy β) =ᶠ[𝓝 x] fun y => 2 * y / (1 - y ^ 2) ^ 2 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using deriv3_spinFreeEnergy β hy
  rw [show 4 = 3 + 1 by rfl, iteratedDeriv_succ, heq.deriv_eq]
  convert h.deriv using 1
  · rfl
  · simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp
    ring

/-- At the critical inverse temperature the first nonzero derivative at zero has order four. -/
theorem critical_spinFreeEnergy_derivatives :
    deriv (spinFreeEnergy 2) 0 = 0 ∧ iteratedDeriv 2 (spinFreeEnergy 2) 0 = 0 ∧
    iteratedDeriv 3 (spinFreeEnergy 2) 0 = 0 ∧ iteratedDeriv 4 (spinFreeEnergy 2) 0 = 2 := by
  have hx : (0 : ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  rw [deriv_spinFreeEnergy 2 hx, deriv2_spinFreeEnergy 2 hx, deriv3_spinFreeEnergy 2 hx,
    deriv4_spinFreeEnergy 2 hx]
  norm_num

/-- The curvature is strictly increasing on the closed-left physical interval. -/
theorem strictMonoOn_curvature_spinFreeEnergy (β : ℝ) :
    StrictMonoOn (iteratedDeriv 2 (spinFreeEnergy β)) (Ico 0 1) := by
  intro x hx y hy hxy
  have hx' : x ∈ Ioo (-1) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hy' : y ∈ Ioo (-1) 1 := ⟨by linarith [hy.1], hy.2⟩
  rw [deriv2_spinFreeEnergy β hx', deriv2_spinFreeEnergy β hy']
  apply add_lt_add_right
  apply one_div_lt_one_div_of_lt
  · nlinarith [mul_pos (by linarith [hy.1] : 0 < 1 + y) (sub_pos.mpr hy.2)]
  · nlinarith [sq_lt_sq' (by linarith [hx.1]) hxy]

/-- At and above the critical temperature the free energy has a unique minimum at zero. -/
theorem strictMonoOn_spinFreeEnergy_of_le_two {β : ℝ} (hβ : β ≤ 2) :
    StrictMonoOn (spinFreeEnergy β) (Icc 0 1) := by
  have hz : (0 : ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  have hz' : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hzero : 0 ≤ iteratedDeriv 2 (spinFreeEnergy β) 0 := by
    rw [deriv2_spinFreeEnergy β hz]
    simp
    linarith
  have hinc : StrictMonoOn (deriv (spinFreeEnergy β)) (Ico 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    · intro x hx
      exact (spinFreeEnergy_deriv2_at β ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hstrict := strictMonoOn_curvature_spinFreeEnergy β hz' ⟨hx.1.le, hx.2⟩ hx.1
      simpa [iteratedDeriv_succ] using hzero.trans_lt hstrict
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_spinFreeEnergy β).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  have hlt := hinc hz' ⟨hx.1.le, hx.2⟩ hx.1
  simpa [deriv_spinFreeEnergy β hz] using hlt

/-- The fourth derivative in Lemma D.7(ii) is strictly increasing as well. -/
theorem strictMonoOn_fourth_spinFreeEnergy (β : ℝ) :
    StrictMonoOn (iteratedDeriv 4 (spinFreeEnergy β)) (Ico 0 1) := by
  intro x hx y hy hxy
  have hxs : x ^ 2 < y ^ 2 := sq_lt_sq' (by linarith [hx.1]) hxy
  have hyr : 0 < 1 - y ^ 2 := by
    nlinarith [mul_pos (by linarith [hy.1] : 0 < 1 + y) (sub_pos.mpr hy.2)]
  have hxr : 0 < 1 - x ^ 2 := by linarith
  rw [deriv4_spinFreeEnergy β ⟨by linarith [hx.1], hx.2⟩,
    deriv4_spinFreeEnergy β ⟨by linarith [hy.1], hy.2⟩]
  calc
    _ < 2 * (3 * y ^ 2 + 1) / (1 - x ^ 2) ^ 3 := by
      apply div_lt_div_of_pos_right _ (by positivity)
      linarith
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr

/-- At `β < 2`, every radius satisfies the displayed curvature condition defining
the maximum in D.2.1. Therefore there is no greatest admissible radius. -/
theorem no_greatest_high_temperature_radius {β : ℝ} (hβ : β < 2) :
    ¬ ∃ c : ℝ, IsGreatest
      {r | 0 ≤ r ∧ ∀ y ∈ Icc (-r) r ∩ Ico 0 1, iteratedDeriv 2 (spinFreeEnergy β) 0 / 2 ≤
        iteratedDeriv 2 (spinFreeEnergy β) y} c := by
  have hz : (0 : ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  have hz' : (0 : ℝ) ∈ Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hc : 0 < iteratedDeriv 2 (spinFreeEnergy β) 0 := by
    rw [deriv2_spinFreeEnergy β hz]
    simp
    linarith
  rintro ⟨c, hc'⟩
  have hbound : c + 1 ≤ c := hc'.2 ⟨by linarith [hc'.1.1], fun y hy => by
    have hle := (strictMonoOn_curvature_spinFreeEnergy β).monotoneOn hz' hy.2 hy.2.1
    linarith⟩
  linarith

/-- Infinite differentiability on the interior, as in Lemma D.7(i). -/
theorem contDiffOn_spinFreeEnergy (β : ℝ) :
    ContDiffOn ℝ ∞ (spinFreeEnergy β) (Ioo (-1) 1) := by
  intro x hx
  have ha : (1 + x) / 2 ≠ 0 := by linarith [hx.1]
  have hb : 1 - (1 + x) / 2 ≠ 0 := by linarith [hx.2]
  apply ContDiffAt.contDiffWithinAt
  unfold spinFreeEnergy
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  fun_prop (disch := assumption)

private theorem spinFreeEnergy_deriv_continuousOn (β : ℝ) :
    ContinuousOn (deriv (spinFreeEnergy β)) (Ico 0 1) := by
  intro y hy
  exact (spinFreeEnergy_deriv2_at β ⟨by linarith [hy.1], hy.2⟩).continuousAt.continuousWithinAt

/-- The trial point in the proof of Lemma D.7(iv) has positive slope. The logarithmic term
in its exact value involves `2 - exp(-β)`. -/
theorem spinFreeEnergy_slope_trial {β : ℝ} (hβ : 0 < β) :
    0 < deriv (spinFreeEnergy β) (1 - Real.exp (-β)) := by
  have h : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp : 0 < Real.exp (-β) := Real.exp_pos _
  have hx : 1 - Real.exp (-β) ∈ Ioo (-1) 1 := ⟨by linarith, by linarith⟩
  rw [(spinFreeEnergy_deriv_log β hx).deriv]
  rw [show 1 - (1 - Real.exp (-β)) = Real.exp (-β) by ring, Real.log_exp]
  have hl : 0 < Real.log (1 + (1 - Real.exp (-β))) := Real.log_pos (by linarith)
  nlinarith [mul_pos hβ hp]

/-- The low-temperature conclusions of Lemma D.7. The minimizer is interior, unique,
lies below the exponential bound, and has strictly positive curvature. -/
private theorem spinFreeEnergy_low_temperature_data {β : ℝ} (hβ : 2 < β) :
    ∃ m ∈ Ioo 0 (1 - Real.exp (-β)),
      (deriv (spinFreeEnergy β) m = 0 ∧ 0 < iteratedDeriv 2 (spinFreeEnergy β) m ∧
        ∀ x ∈ Icc 0 1, x ≠ m → spinFreeEnergy β m < spinFreeEnergy β x) ∧
        (∃ a ∈ Ioo (0 : ℝ) 1, deriv (spinFreeEnergy β) a < 0 ∧
          0 < iteratedDeriv 2 (spinFreeEnergy β) a) ∧ Real.sqrt (1 - 2 / β) < m ∧
          ∀ x ∈ Ioo 0 m, deriv (spinFreeEnergy β) x < 0 := by
  let t := Real.sqrt (1 - 2 / β)
  let r := 1 - Real.exp (-β)
  let f := spinFreeEnergy β
  have hβp : 0 < β := by linarith
  have ha : 0 < 1 - 2 / β := sub_pos.mpr ((div_lt_one hβp).mpr hβ)
  have ht0 : 0 < t := Real.sqrt_pos.mpr ha
  have htsq : t ^ 2 = 1 - 2 / β := Real.sq_sqrt ha.le
  have ht1 : t < 1 := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hβp]
  have hr0 : 0 < r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hr1 : r < 1 := sub_lt_self _ (Real.exp_pos _)
  have ht : t ∈ Ico 0 1 := ⟨ht0.le, ht1⟩
  have hcurv : iteratedDeriv 2 f t = 0 := by
    rw [deriv2_spinFreeEnergy β ⟨by linarith, ht1⟩, htsq]
    field_simp
    ring
  have hD0 : deriv f 0 = 0 := by
    rw [deriv_spinFreeEnergy β ⟨by norm_num, by norm_num⟩]
    simp
  have hc := spinFreeEnergy_deriv_continuousOn β
  have hd_eq {x : ℝ} : deriv (deriv f) x = iteratedDeriv 2 f x := by
    simp [iteratedDeriv_succ]
  have hleft : StrictAntiOn (deriv f) (Icc 0 t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hc.mono fun x hx => ⟨hx.1, hx.2.trans_lt ht1⟩)
    intro x hx
    rw [interior_Icc] at hx
    rw [hd_eq, ← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ⟨hx.1.le, hx.2.trans ht1⟩ ht hx.2
  have hright : StrictMonoOn (deriv f) (Ico t 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _) (hc.mono fun x hx => ⟨ht0.le.trans hx.1, hx.2⟩)
    intro x hx
    rw [interior_Ico] at hx
    rw [hd_eq, ← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨ht0.le.trans hx.1.le, hx.2⟩ hx.1
  have hDt : deriv f t < 0 := (hleft ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0).trans_eq hD0
  have hDr : 0 < deriv f r := spinFreeEnergy_slope_trial hβp
  have htr : t < r := by
    by_contra! hrt
    have := hleft ⟨le_rfl, ht0.le⟩ ⟨hr0.le, hrt⟩ hr0
    linarith
  have hct : ContinuousOn (deriv f) (Icc t r) :=
    hc.mono fun x hx => ⟨ht0.le.trans hx.1, hx.2.trans_lt hr1⟩
  obtain ⟨m, hm, hm0⟩ := intermediate_value_Icc htr.le hct ⟨hDt.le, hDr.le⟩
  have htm : t < m := lt_of_le_of_ne hm.1 (fun h => by rw [← h] at hm0; linarith)
  have hmr : m < r := lt_of_le_of_ne hm.2 (fun h => by rw [h] at hm0; linarith)
  have hm1 := hmr.trans hr1
  have hmp := ht0.trans htm
  have hneg : StrictAntiOn f (Icc 0 m) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_spinFreeEnergy β).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    by_cases hxt : x ≤ t
    · exact (hleft ⟨le_rfl, ht0.le⟩ ⟨hx.1.le, hxt⟩ hx.1).trans_eq hD0
    · exact (hright ⟨le_of_not_ge hxt, hx.2.trans hm1⟩ ⟨htm.le, hm1⟩ hx.2).trans_eq hm0
  have hpos : StrictMonoOn f (Icc m 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_spinFreeEnergy β).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    exact hm0.symm.trans_lt (hright ⟨htm.le, hm1⟩ ⟨(htm.trans hx.1).le, hx.2⟩ hx.1)
  refine ⟨m, ⟨hmp, hmr⟩, ⟨hm0, ?_, ?_⟩, ?_, htm, ?_⟩
  · rw [← hcurv]
    exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨hmp.le, hm1⟩ htm
  · intro x hx hxm
    rcases lt_or_gt_of_ne hxm with hlt | hgt
    · exact hneg ⟨hx.1, hlt.le⟩ ⟨hmp.le, le_rfl⟩ hlt
    · exact hpos ⟨le_rfl, hm1.le⟩ ⟨hgt.le, hx.2⟩ hgt
  · obtain ⟨a, hta, ham⟩ := exists_between htm
    have ha0 := ht0.trans hta
    have ha1 := ham.trans hm1
    refine ⟨a, ⟨ha0, ha1⟩, ?_, ?_⟩
    · exact (hright ⟨hta.le, ha1⟩ ⟨htm.le, hm1⟩ ham).trans_eq hm0
    · rw [← hcurv]
      exact strictMonoOn_curvature_spinFreeEnergy β ht ⟨ha0.le, ha1⟩ hta
  · intro x hx
    by_cases hxt : x ≤ t
    · exact (hleft ⟨le_rfl, ht0.le⟩ ⟨hx.1.le, hxt⟩ hx.1).trans_eq hD0
    · exact (hright ⟨le_of_not_ge hxt, hx.2.trans hm1⟩ ⟨htm.le, hm1⟩ hx.2).trans_eq hm0

/-- The low-temperature conclusions of Lemma D.7. The minimizer is interior, unique,
lies below the exponential bound, and has strictly positive curvature. -/
theorem spinFreeEnergy_low_temperature {β : ℝ} (hβ : 2 < β) :
    ∃ m ∈ Ioo 0 (1 - Real.exp (-β)),
      deriv (spinFreeEnergy β) m = 0 ∧ 0 < iteratedDeriv 2 (spinFreeEnergy β) m ∧
        ∀ x ∈ Icc 0 1, x ≠ m → spinFreeEnergy β m < spinFreeEnergy β x := by
  obtain ⟨m, hm, hd, _⟩ := spinFreeEnergy_low_temperature_data hβ
  exact ⟨m, hm, hd⟩
theorem spinFreeEnergy_unique_minimum {β : ℝ} (hβ : 0 ≤ β) :
    ∃ m ∈ Icc 0 (1 - Real.exp (-β)),
      IsMinOn (spinFreeEnergy β) (Icc 0 1) m ∧
        ∀ y ∈ Icc 0 1, IsMinOn (spinFreeEnergy β) (Icc 0 1) y → y = m := by
  by_cases hb : β ≤ 2
  · have h := strictMonoOn_spinFreeEnergy_of_le_two hb
    have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    refine ⟨0, ⟨le_rfl, sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))⟩, ?_, ?_⟩
    · exact isMinOn_iff.mpr fun x hx => h.monotoneOn hz hx hx.1
    · intro y hy hmin
      by_contra hy0
      exact (h hz hy (lt_of_le_of_ne hy.1 (Ne.symm hy0))).not_ge (isMinOn_iff.mp hmin 0 hz)
  · obtain ⟨m, hm, _, _, hmin⟩ := spinFreeEnergy_low_temperature (lt_of_not_ge hb)
    have hm' : m ∈ Icc 0 1 :=
      ⟨hm.1.le, hm.2.le.trans (sub_le_self _ (Real.exp_pos _).le)⟩
    refine ⟨m, ⟨hm.1.le, hm.2.le⟩, ?_, ?_⟩
    · apply isMinOn_iff.mpr
      intro x hx
      rcases eq_or_ne x m with rfl | hxm
      · exact le_rfl
      · exact (hmin x hx hxm).le
    · intro y hy hmin'
      by_contra hym
      exact (hmin y hy hym).not_ge (isMinOn_iff.mp hmin' m hm')
private theorem spinFreeEnergy_min_derivatives {β m : ℝ} (hm : m ∈ Icc 0 1)
    (hmin : IsMinOn (spinFreeEnergy β) (Icc 0 1) m) :
    deriv (spinFreeEnergy β) m = 0 ∧ 0 ≤ iteratedDeriv 2 (spinFreeEnergy β) m := by
  by_cases hβ : β ≤ 2
  · have hmono := strictMonoOn_spinFreeEnergy_of_le_two hβ
    have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hzero : m = 0 := by
      by_contra hm0
      exact (hmono hz hm (lt_of_le_of_ne hm.1 (Ne.symm hm0))).not_ge (isMinOn_iff.mp hmin 0 hz)
    subst m
    have hx : (0 : ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
    rw [deriv_spinFreeEnergy β hx, deriv2_spinFreeEnergy β hx]
    simp
    linarith
  · obtain ⟨z, hz, hz₁, hz₂, hzmin⟩ := spinFreeEnergy_low_temperature (lt_of_not_ge hβ)
    have hz' : z ∈ Icc 0 1 := ⟨hz.1.le, hz.2.le.trans (sub_le_self _ (Real.exp_pos _).le)⟩
    have heq : m = z := by
      by_contra hmz
      exact (hzmin m hm hmz).not_ge (isMinOn_iff.mp hmin z hz')
    exact heq.symm ▸ ⟨hz₁, hz₂.le⟩

/-- Lemma D.8 on its differentiability domain. The uniform lower bound is achieved
at the left endpoint of the half-open interval. -/
theorem spinFreeEnergy_right_slope_lower {β m c : ℝ} (hm : m ∈ Icc 0 1)
    (hmin : IsMinOn (spinFreeEnergy β) (Icc 0 1) m) (hc : 0 < c) (hmc : m + c < 1) :
    0 < deriv (spinFreeEnergy β) (m + c) ∧ ∀ x ∈ Ico (m + c) 1,
      deriv (spinFreeEnergy β) (m + c) ≤ deriv (spinFreeEnergy β) x := by
  obtain ⟨hz, hcurv⟩ := spinFreeEnergy_min_derivatives hm hmin
  have hm1 : m < 1 := by linarith
  have hinc : StrictMonoOn (deriv (spinFreeEnergy β)) (Ico m 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
      ((spinFreeEnergy_deriv_continuousOn β).mono fun x hx => ⟨hm.1.trans hx.1, hx.2⟩)
    intro x hx
    rw [interior_Ico] at hx
    have hlt := strictMonoOn_curvature_spinFreeEnergy β ⟨hm.1, hm1⟩
      ⟨hm.1.trans hx.1.le, hx.2⟩ hx.1
    simpa [iteratedDeriv_succ] using hcurv.trans_lt hlt
  have hlt : m < m + c := by linarith
  exact ⟨hz.symm.trans_lt (hinc ⟨le_rfl, hm1⟩ ⟨hlt.le, hmc⟩ hlt), fun x hx =>
    hinc.monotoneOn ⟨hlt.le, hmc⟩ ⟨hlt.le.trans hx.1, hx.2⟩ hx.1⟩
theorem freeEnergy_eq (β : ℝ) : DaviesMFHeis.fBeta β = spinFreeEnergy β := by
  funext x
  simp [DaviesMFHeis.fBeta, spinFreeEnergy, neg_div]
theorem minimizer_eq (β m : ℝ) (hm : m ∈ Icc 0 1)
    (hmin : IsMinOn (fBeta β) (Icc 0 1) m)
    (huniq : ∀ y ∈ Icc 0 1, IsMinOn (fBeta β) (Icc 0 1) y → y = m) :
    xStar β = m := by
  unfold xStar
  rw [show {x | x ∈ Icc (0 : ℝ) 1 ∧ IsMinOn (fBeta β) (Icc 0 1) x} = {m} by
    ext x
    constructor
    · intro ⟨hx, h⟩
      exact huniq x hx h
    · rintro (rfl : x = m)
      exact ⟨hm, hmin⟩, csInf_singleton]

theorem zero_min {β : ℝ} (hb : β ≤ 2) (m : ℝ) (hm : m ∈ Icc 0 1)
    (hmin : IsMinOn (spinFreeEnergy β) (Icc 0 1) m) : m = 0 := by
  by_contra h
  have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  exact (strictMonoOn_spinFreeEnergy_of_le_two hb hz hm (lt_of_le_of_ne hm.1 (Ne.symm h))).not_ge
    (isMinOn_iff.mp hmin 0 hz)
theorem lemma_D_7 (β : ℝ) (hβ : 0 ≤ β) :
    (ContinuousOn (fBeta β) (Icc 0 1) ∧ ContDiffOn ℝ (⊤ : ℕ∞) (fBeta β) (Ioo 0 1)) ∧
    (StrictMonoOn (iteratedDeriv 2 (fBeta β)) (Ico 0 1) ∧
      StrictMonoOn (iteratedDeriv 4 (fBeta β)) (Ico 0 1)) ∧
    (∃! x : ℝ, x ∈ Icc (0 : ℝ) 1 ∧ IsMinOn (fBeta β) (Icc 0 1) x) ∧
    (xStar β ∈ Icc (0 : ℝ) 1 ∧ IsMinOn (fBeta β) (Icc 0 1) (xStar β) ∧
      0 ≤ xStar β ∧ xStar β ≤ 1 - Real.exp (-β)) ∧
    (β < 2 → xStar β = 0 ∧ 0 < iteratedDeriv 2 (fBeta β) (xStar β)) ∧
    (β = 2 → xStar β = 0 ∧ iteratedDeriv 2 (fBeta β) (xStar β) = 0 ∧
      iteratedDeriv 3 (fBeta β) (xStar β) = 0 ∧ 0 < iteratedDeriv 4 (fBeta β) (xStar β)) ∧
    (2 < β → 0 < xStar β ∧ 0 < iteratedDeriv 2 (fBeta β) (xStar β)) := by
  obtain ⟨m, hm, hmin, huniq⟩ := spinFreeEnergy_unique_minimum hβ
  have hm1 := hm.2.trans_lt (sub_lt_self _ (Real.exp_pos _))
  have hmem : m ∈ Icc 0 1 := ⟨hm.1, hm1.le⟩
  have hs : xStar β = m := by
    apply minimizer_eq β m hmem <;> rwa [freeEnergy_eq]
  rw [hs, freeEnergy_eq]
  have hz : (0 : ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  refine ⟨⟨(continuous_spinFreeEnergy β).continuousOn, (contDiffOn_spinFreeEnergy β).mono
    (fun x hx => ⟨by linarith [hx.1], hx.2⟩)⟩, ⟨strictMonoOn_curvature_spinFreeEnergy β,
    strictMonoOn_fourth_spinFreeEnergy β⟩, ⟨m, ⟨hmem, hmin⟩, fun y hy => huniq y hy.1 hy.2⟩,
    ⟨hmem, hmin, hm⟩, ?_, ?_, ?_⟩
  · intro hb
    have he := zero_min hb.le m hmem hmin
    refine ⟨he, ?_⟩
    rw [he, deriv2_spinFreeEnergy β hz]
    norm_num
    linarith
  · rintro rfl
    have he := zero_min le_rfl m hmem hmin
    obtain ⟨_, h₂, h₃, h₄⟩ := critical_spinFreeEnergy_derivatives
    exact ⟨he, he ▸ h₂, he ▸ h₃, he ▸ (by linarith : 0 < iteratedDeriv 4 (spinFreeEnergy 2) 0)⟩
  · intro hb
    obtain ⟨z, hz', _, h₂, hstrict⟩ := spinFreeEnergy_low_temperature hb
    have hz1 : z ∈ Icc 0 1 := ⟨hz'.1.le, hz'.2.le.trans (sub_le_self _ (Real.exp_pos _).le)⟩
    have he : m = z := by
      by_contra h
      exact (hstrict m hmem h).not_ge (isMinOn_iff.mp hmin z hz1)
    exact he ▸ ⟨hz'.1, h₂⟩
private theorem half_value_radius {F : ℝ → ℝ} {x : ℝ} (hf : ContinuousAt F x)
    (hp : 0 < F x) : ∃ δ > 0, ∀ y ∈ Icc (x - δ) (x + δ), (1 / 2) * F x ≤ F y := by
  have hn : F ⁻¹' Ioi ((1 / 2) * F x) ∈ 𝓝 x := hf (Ioi_mem_nhds (by linarith))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨ε / 2, half_pos hε, fun y hy ↦ le_of_lt (hb ?_)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

/-- The mission's capped radius is positive and ends strictly before one. -/
theorem cBeta_bounds (β : ℝ) (hβ : 0 ≤ β) :
    0 < cBeta β ∧ xStar β + cBeta β < 1 := by
  obtain ⟨_, hmono, _, ⟨hm, _, _, hcap⟩, hhot, hcrit, hcold⟩ := lemma_D_7 β hβ
  let m := xStar β
  have hm' : 0 ≤ m := hm.1
  have hm1 : m < 1 := hcap.trans_lt (sub_lt_self _ (Real.exp_pos _))
  have hwindow : ∃ δ > 0, ∀ y ∈ Icc (m - δ) (m + δ) ∩ Ico 0 1, cCond β y := by
    by_cases he : β = 2
    · obtain ⟨hmz, _, _, hp⟩ := hcrit he
      refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
      rw [cCond, if_pos he]
      have hmy : m ≤ y := by simpa [m, hmz] using hy.2.1
      have hle := hmono.2.monotoneOn ⟨hm', hm1⟩ hy.2 hmy
      linarith
    · let F : ℝ → ℝ := fun x ↦ -β / 2 + 1 / (1 - x ^ 2)
      have hformula {x : ℝ} (hx : x ∈ Ico 0 1) : iteratedDeriv 2 (fBeta β) x = F x := by
        rw [freeEnergy_eq]
        exact deriv2_spinFreeEnergy β ⟨by linarith [hx.1], hx.2⟩
      have hfm := hformula (x := m) ⟨hm', hm1⟩
      have hp : 0 < F m := by
        rw [← hfm]
        rcases lt_or_gt_of_ne he with hb | hb
        · exact (hhot hb).2
        · exact (hcold hb).2
      have hden : 1 - m ^ 2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hm1) (show 0 < 1 + m by linarith)]
      have hcont : ContinuousAt F m := by dsimp [F]; fun_prop (disch := assumption)
      obtain ⟨δ, hδ, hwin⟩ := half_value_radius hcont hp
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩
      rw [cCond, if_neg he, hformula hy.2]
      exact hfm ▸ hwin y hy.1
  obtain ⟨δ, hδ, hwin⟩ := hwindow
  let cap := (1 - m) / 2
  have hcapPos : 0 < cap := half_pos (sub_pos.mpr hm1)
  let S := {c : ℝ | 0 ≤ c ∧ c ≤ cap ∧ ∀ y ∈ Icc (m - c) (m + c) ∩ Ico 0 1, cCond β y}
  have hmem : min δ cap ∈ S := by
    refine ⟨(lt_min hδ hcapPos).le, min_le_right _ _, fun y hy ↦ hwin y ⟨?_, hy.2⟩⟩
    constructor <;> linarith [hy.1.1, hy.1.2, min_le_left δ cap]
  have hub : ∀ t ∈ S, t ≤ cap := fun _ ht ↦ ht.2.1
  have hlo : min δ cap ≤ sSup S := le_csSup ⟨cap, hub⟩ hmem
  have hhi : sSup S ≤ cap := csSup_le ⟨_, hmem⟩ hub
  change 0 < sSup S ∧ m + sSup S < 1
  refine ⟨(lt_min hδ hcapPos).trans_le hlo, ?_⟩
  dsimp [cap] at hhi
  linarith



private theorem spinFreeEnergy_slope_on_left {β a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hs : deriv (spinFreeEnergy β) a < 0) :
    ∃ d > 0, ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y := by
  have hcon : ConvexOn ℝ (Ico 0 1) (deriv (spinFreeEnergy β)) := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ico _ _) (spinFreeEnergy_deriv_continuousOn β)
    · intro y hy
      rw [interior_Ico] at hy
      exact (spinFreeEnergy_deriv2_at β ⟨by linarith [hy.1], hy.2⟩).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Ico]
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
        (strictMonoOn_curvature_spinFreeEnergy β).monotoneOn.mono Ioo_subset_Ico_self
  have hzero : deriv (spinFreeEnergy β) 0 = 0 := by
    rw [deriv_spinFreeEnergy β ⟨by norm_num, by norm_num⟩]
    simp
  refine ⟨-deriv (spinFreeEnergy β) a / a, div_pos (neg_pos.mpr hs) ha.1, ?_⟩
  intro y hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp [hzero]
  have hh := hcon.secant_mono ⟨le_rfl, zero_lt_one⟩ ⟨hy.1, hy.2.trans_lt ha.2⟩
    ⟨ha.1.le, ha.2⟩ hy0.ne' ha.1.ne' hy.2
  rw [hzero, sub_zero, sub_zero, sub_zero, sub_zero, div_le_iff₀ hy0] at hh
  simpa [neg_div] using hh

/-- Below the critical temperature there is a point of positive curvature while the
free-energy slope is still negative. On the interval up to this point its magnitude is
bounded below by a positive multiple of the scaled spin. -/
theorem exists_spinFreeEnergy_drift_cut {β : ℝ} (hβ : 2 < β) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∃ d > 0, 0 < iteratedDeriv 2 (spinFreeEnergy β) a ∧
      ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y := by
  obtain ⟨_, _, _, ⟨a, ha, hs, hc⟩, _⟩ := spinFreeEnergy_low_temperature_data hβ
  obtain ⟨d, hd, h⟩ := spinFreeEnergy_slope_on_left ha hs
  exact ⟨a, ha, d, hd, hc, h⟩

/-- For every left cutoff strictly below the low-temperature minimizer the slope has a
negative linear upper bound on the entire preceding interval. The inflection point lies
strictly before the minimizer, so it can itself be used as such a cutoff. -/
theorem exists_low_temperature_left_cutoffs {β : ℝ} (hβ : 2 < β) :
    ∃ m ∈ Ioo 0 (1 - Real.exp (-β)), IsMinOn (spinFreeEnergy β) (Icc 0 1) m ∧
      Real.sqrt (1 - 2 / β) < m ∧ ∀ a ∈ Ioo 0 m, ∃ d > 0,
        ∀ y ∈ Icc 0 a, deriv (spinFreeEnergy β) y ≤ -d * y := by
  obtain ⟨m, hm, ⟨_, _, hmin⟩, _, ht, hneg⟩ := spinFreeEnergy_low_temperature_data hβ
  refine ⟨m, hm, isMinOn_iff.mpr (fun x hx ↦ ?_), ht, fun a ha ↦ ?_⟩
  · rcases eq_or_ne x m with rfl | h
    · exact le_rfl
    · exact (hmin x hx h).le
  · exact spinFreeEnergy_slope_on_left ⟨ha.1, (ha.2.trans hm.2).trans
      (sub_lt_self _ (Real.exp_pos _))⟩ (hneg a ha)



end DaviesPortAux

namespace DaviesMissionPort

open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)

/-- Positive partition function of the mission's concrete Hamiltonian. -/
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1

end DaviesMissionPort

open Set Finset DaviesMFHeis MFHeisGibbs DaviesPortAux
namespace DaviesPort.LeftRegions

/-- The decreasing spin grid gives integer distances below any upper spin. -/
private theorem sum_grid {n : ℕ} {m : ℝ} (hm : m ∈ spins n) {L A q : ℝ}
    (hA : 0 ≤ A) (hq : 0 ≤ q) (hq1 : q < 1) (β : ℝ)
    (hp : ∀ s ∈ spins n, L ≤ 2*s/n → 2*s/n ≤ 2*m/n →
      ∀ j : ℕ, m-s = j → piS β n s ≤ A * q^j) (hn : 0 < n) :
    piX β n L (2*m/n) ≤ A / (1-q) := by
  classical
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
  let v (i : ℕ) : ℝ := (n : ℝ)/2-i
  let I := (range (n/2+1)).filter (fun i => L ≤ 2*v i/n ∧ 2*v i/n ≤ 2*v k/n)
  have hki {i} (hi : i ∈ I) : k ≤ i := by
    have H := (mem_filter.mp hi).2.2
    have H' := (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn : (0:ℝ)<n)).mp H
    dsimp [v] at H'
    exact_mod_cast (by linarith : (k:ℝ) ≤ i)
  have he : piX β n L (2*v k/n) = ∑ i ∈ I, piS β n (v i) := by
    unfold piX spins
    rw [sum_filter, sum_image, sum_filter]
    intro a _ b _ h
    exact_mod_cast (sub_right_inj.mp h : (a:ℝ) = b)
  change piX β n L (2*v k/n) ≤ _
  rw [he]
  calc
    _ ≤ ∑ i ∈ I, A*q^(i-k) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hir,hl,hu⟩ := mem_filter.mp hi
      apply hp _ (mem_image.mpr ⟨i, hir, rfl⟩) hl hu
      rw [Nat.cast_sub (hki hi)]
      ring
    _ = A * ∑ j ∈ I.image (fun i => i-k), q^j := by
      rw [mul_sum, sum_image]
      intro i hi j hj hij
      change i-k = j-k at hij
      have hi' := hki hi
      have hj' := hki hj
      omega
    _ ≤ A * ∑ j ∈ range (n/2+1), q^j := by
      apply mul_le_mul_of_nonneg_left _ hA
      apply sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
        exact mem_range.mpr ((Nat.sub_le ..).trans_lt (mem_range.mp (mem_filter.mp hi).1))
      · intros; positivity
    _ ≤ _ := by
      have H : (∑ j ∈ range (n/2+1), q^j) = (1-q^(n/2+1))/(1-q) := by
        rw [geom_sum_eq hq1.ne]
        field_simp [sub_ne_zero.mpr hq1.ne,sub_ne_zero.mpr hq1.ne'] <;> ring
      rw [H, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by linarith)
      nlinarith [mul_nonneg hA (pow_nonneg hq (n/2+1))]

private noncomputable def profile (β : ℝ) (n : ℕ) (x : ℝ) :=
  (n / partition β n * Real.exp (β/2) * (x+1/n)^2 * Real.exp (-(n*fBeta β x)))

private theorem slope_diff {β a d L x y : ℝ} (ha : a < 1) (hy : 0 ≤ y)
    (hL : L ≤ y) (hyx : y ≤ x) (hxa : x ≤ a) (hd : 0 ≤ d)
    (drift : ∀ z ∈ Icc 0 a, deriv (spinFreeEnergy β) z ≤ -d*z) :
    d*L*(x-y) ≤ fBeta β y - fBeta β x := by
  rw [freeEnergy_eq]
  rcases hyx.eq_or_lt with rfl | h
  · simp
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope (spinFreeEnergy β) h
    (continuous_spinFreeEnergy β).continuousOn (fun z hz =>
      (contDiffOn_spinFreeEnergy β).differentiableOn (by norm_num) z
        (show z ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [hz.1], by linarith [hz.2]⟩)
        |>.differentiableAt (isOpen_Ioo.mem_nhds ⟨by linarith [hz.1], by linarith [hz.2]⟩)
        |>.differentiableWithinAt)
  have H := drift z ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have H' : deriv (spinFreeEnergy β) z ≤ -(d*L) := by nlinarith [mul_nonneg hd (sub_nonneg.mpr (hL.trans hz.1.le))]
  rw [he,div_le_iff₀ (sub_pos.mpr h)] at H'
  linarith

private theorem mass_bound {C β : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ β) {n : ℕ} (hn : 0 < n)
    {m L b A r E : ℝ} (hm : m ∈ spins n) (hL : 0 ≤ L) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hx : 2*m/n ≤ b) (hr : 0 < r) (hA : 0 < A)
    (hden : 1 ≤ A * Real.sqrt (1-b^2))
    (pointwise : ∀ s ∈ spins n, piS β n s ≤ C * (Real.sqrt n / partition β n *
        gBeta β n (2*s/n) * Real.exp (-(n*fBeta β (2*s/n)))))
    (hslope : ∀ y ∈ Icc L (2*m/n), r*(2*m/n-y) ≤ fBeta β y - fBeta β (2*m/n) + E/n) :
    piX β n L (2*m/n) ≤
      (C*A*Real.exp E * (1+1/(2*r)) / Real.sqrt n) * profile β n (2*m/n) := by
  let x := 2*m/n
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hZ := DaviesMissionPort.partition_pos n β
  have hsqrt := Real.sqrt_pos.mpr hn'
  let K := C * (Real.sqrt n / partition β n * (A*(x+1/n)^2) * Real.exp (β/2) *
    (Real.exp (-(n*fBeta β x)) * Real.exp E))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let q := Real.exp (-(2*r))
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum := sum_grid (L := L) (A := K) (q := q) hm hK hq.le hq1 β (by
    intro s hs hl hu j hj
    let y := 2*s/n
    have hy : 0 ≤ y := hL.trans hl
    have hyb : y ≤ b := hu.trans hx
    have hpos : 0 < 1-b^2 := by nlinarith [mul_pos (sub_pos.mpr hb1) (by linarith : 0<1+b)]
    have hrad : 1-b^2 ≤ 1-y^2+4/n := by nlinarith [sq_le_sq' (by linarith : -b ≤ y) hyb, (by positivity : (0:ℝ) ≤ 4/n)]
    have hd' := Real.sqrt_le_sqrt hrad
    have hd : (y+1/n)^2 / Real.sqrt (1-y^2+4/n) ≤ A*(x+1/n)^2 := by
      apply (div_le_iff₀ (Real.sqrt_pos.mpr (hpos.trans_le hrad))).mpr
      have hh : 1 ≤ A*Real.sqrt (1-y^2+4/n) := hden.trans (mul_le_mul_of_nonneg_left hd' hA.le)
      calc
        _ ≤ (x+1/n)^2 := by gcongr
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg (x+1/n))]
    have hexp : Real.exp (β/2*y) ≤ Real.exp (β/2) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hb (sub_nonneg.mpr (hyb.trans hb1.le))])
    have hg := mul_le_mul hd hexp (Real.exp_pos _).le (by positivity)
    have he := hslope y ⟨hl,hu⟩
    have hdist : (n:ℝ)*(x-y) = 2*j := by dsimp [x,y]; field_simp; linarith [hj]
    have he' : -(n*fBeta β y) ≤ -(n*fBeta β x)+E+(-(2*r))*(j:ℝ) := by
      have h := mul_le_mul_of_nonneg_left he hn'.le
      rw [mul_add, mul_div_cancel₀ _ hn'.ne'] at h
      nlinarith only [h,congrArg (r * ·) hdist]
    have hw := Real.exp_le_exp.mpr he'
    rw [Real.exp_add, Real.exp_add, mul_comm (-(2*r)), Real.exp_nat_mul] at hw
    calc
      _ ≤ _ := pointwise s hs
      _ ≤ C * (Real.sqrt n / partition β n *
            (A*(x+1/n)^2 * Real.exp (β/2)) * ((Real.exp (-(n*fBeta β x))*Real.exp E)*q^j)) := by
        change C * (Real.sqrt n / partition β n * (((y+1/n)^2 / Real.sqrt (1-y^2+4/n)) * Real.exp (β/2*y)) * Real.exp (-(n*fBeta β y))) ≤ _
        exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hg (by positivity)) hw (Real.exp_pos _).le (by positivity)) hC
      _ = _ := by dsimp [K]; ring) hn
  have hfac : 1/(1-q) ≤ 1+1/(2*r) := by
    have he := Real.add_one_le_exp (2*r)
    dsimp [q]
    rw [Real.exp_neg]
    have hp : 1 < Real.exp (2*r) := Real.one_lt_exp_iff.mpr (by linarith)
    have hpos : 0 < 1-(Real.exp (2*r))⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
    apply (div_le_iff₀ hpos).mpr
    let u := Real.exp (2*r)
    change 1 ≤ (1+1/(2*r))*(1-u⁻¹)
    have hu : 0 < u := Real.exp_pos _
    have hr2 : 0 < 2*r := by linarith
    rw [show (1+1/(2*r))*(1-u⁻¹) = ((2*r+1)*(u-1))/(2*r*u) by field_simp [hr.ne',hu.ne'] <;> ring]
    apply (le_div_iff₀ (mul_pos hr2 hu)).mpr
    change 2*r+1 ≤ u at he
    nlinarith only [he]
  apply hsum.trans
  calc
    K / (1-q) ≤ K * (1+1/(2*r)) := by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hfac hK
    _ = _ := by
      dsimp [K, profile, x]
      rw [show (n:ℝ) / partition β n = Real.sqrt n * (Real.sqrt n / partition β n) by
        rw [← mul_div_assoc, Real.mul_self_sqrt hn'.le]]
      field_simp [hsqrt.ne',hn'.ne',hZ.ne',hr.ne'] <;> ring

theorem proposition_D_9 :
    ∃ C > (0 : ℝ), ∀ β : ℝ, 2 < β → ∃ Cβ > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m ∈ spins n,
      (2 * m / n ∈ RLeft1 n → piX β n 0 (2 * m / n) ≤
        C * (n / partition β n * Real.exp (β / 2) * (2 * m / n + 1 / n) ^ 2 *
          Real.exp (-(n * fBeta β (2 * m / n))))) ∧
      (2 * m / n ∈ RLeft2 β n → piX β n ((n : ℝ) ^ (-(1 / 2 : ℝ))) (2 * m / n) ≤
        Cβ * (n / partition β n * Real.exp (β / 2) * (2 * m / n + 1 / n) ^ 2 *
          Real.exp (-(n * fBeta β (2 * m / n))))) ∧
      (2 * m / n ∈ RLeft3 β → piX β n (xInfl β) (2 * m / n) ≤
        C * (n / partition β n * Real.exp (β / 2) * (2 * m / n + 1 / n) ^ 2 *
          Real.exp (-(n * fBeta β (2 * m / n))))) := by
  obtain ⟨_, _, C, hC, hpoint⟩ := lemma_D_4
  refine ⟨max 1 (4*C*Real.exp 1), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro β hβ
  have hβ' : 0 ≤ β := by linarith
  obtain ⟨m, hm, hmin, ht, hcuts⟩ := exists_low_temperature_left_cutoffs hβ
  obtain ⟨_,_,⟨_,_,huniq⟩,⟨hstar,hsmin,_⟩,_⟩ := lemma_D_7 β hβ'
  have hme : m = xStar β := by
    have hm' : m ∈ Icc (0:ℝ) 1 := ⟨hm.1.le,by linarith [hm.2,Real.exp_pos (-β)]⟩
    rw [← freeEnergy_eq] at hmin
    exact (huniq m ⟨hm',hmin⟩).trans (huniq _ ⟨hstar,hsmin⟩).symm
  let t := xInfl β
  have ht0 : 0 < t := Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith : 0<β)).mpr hβ))
  let b := max t (xStar β-cBeta β)
  have htb : t ≤ b := le_max_left .. 
  have hb0 := ht0.trans_le htb
  have hbm : b < m := max_lt ht (by linarith [(cBeta_bounds β hβ').1])
  have hb1 : b < 1 := by linarith [hm.2,Real.exp_pos (-β)]
  obtain ⟨d,hd,drift⟩ := hcuts b ⟨hb0,hbm⟩
  let A := 1 / Real.sqrt (1-b^2)
  have hAroot : 0 < Real.sqrt (1-b^2) := Real.sqrt_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr hb1) (by linarith : 0<1+b)])
  have hA : 0 < A := by dsimp [A]; positivity
  have hden : 1 ≤ A*Real.sqrt (1-b^2) := by dsimp [A]; rw [one_div_mul_cancel hAroot.ne']
  let K := C*A*(1+1/(2*(d*t)))
  obtain ⟨J,hJ⟩ := exists_nat_ge ((max 2 (max K (1/b)))^2)
  refine ⟨C*A*(1+1/(2*d)), by positivity, max 2 J, ?_⟩
  intro n hn u hu
  have hn2 := (le_max_left 2 J).trans hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let v := Real.sqrt n
  have hv : 0 < v := Real.sqrt_pos.mpr hn'
  have hv2 : v^2 = n := Real.sq_sqrt hn'.le
  have hsize : max 2 (max K (1/b)) ≤ v := by
    have hh : ((max 2 (max K (1/b))) : ℝ)^2 ≤ n := hJ.trans (by exact_mod_cast (le_max_right 2 J).trans hn)
    nlinarith [sq_nonneg (max 2 (max K (1/b)) + v), le_max_left (2:ℝ) (max K (1/b))]
  have hvbig := (le_max_left (2:ℝ) (max K (1/b))).trans hsize
  have hKV := ((le_max_left K (1/b)).trans (le_max_right 2 _)).trans hsize
  have hinv := ((le_max_right K (1/b)).trans (le_max_right 2 _)).trans hsize
  have hab : 1/v ≤ b := (div_le_iff₀ hv).mpr (by linarith [(div_le_iff₀ hb0).mp hinv])
  have hinvhalf : (n:ℝ)^(-(1/2:ℝ)) = 1/v := by rw [Real.rpow_neg hn'.le, ← Real.sqrt_eq_rpow,one_div]
  let x := 2*u/n
  have hp := fun s hs => (hpoint β hβ' n hn2 s hs).2
  have hF : 0 ≤ profile β n x := by dsimp [profile]; have := DaviesMissionPort.partition_pos n β; positivity
  constructor
  · intro hx
    change x ∈ Set.Ico (0:ℝ) _ at hx
    rw [hinvhalf] at hx
    have hxhalf : x ≤ 1/2 := hx.2.le.trans ((div_le_div_iff₀ hv (by norm_num : (0:ℝ)<2)).mpr (by linarith))
    have hd0 : 1 ≤ (2:ℝ)*Real.sqrt (1-(1/2:ℝ)^2) := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1-(1/2:ℝ)^2),Real.sqrt_nonneg (1-(1/2:ℝ)^2)]
    have H := mass_bound hC.le hβ' ((by omega : 0 < n)) hu (L:=0) le_rfl (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) hxhalf (by positivity : 0<1/v) (by norm_num) hd0 hp (E:=1) (by
        intro y hy
        have HH := slope_diff hb1 hy.1 (L:=0) hy.1 hy.2 (hx.2.le.trans hab) hd.le drift
        simp only [mul_zero,zero_mul] at HH
        have hxv : (1/v)*(x-y) ≤ (1/v)*(1/v) := mul_le_mul_of_nonneg_left (by linarith [hy.1,hx.2]) (by positivity)
        rw [show (1/v)*(1/v)=1/(n:ℝ) by rw [← hv2]; ring] at hxv
        linarith)
    apply H.trans
    apply mul_le_mul_of_nonneg_right _ hF
    apply le_trans _ (le_max_right ..)
    change C*2*Real.exp 1*(1+1/(2*(1/v)))/v ≤ _
    rw [show 1/(2*(1/v))=v/2 by field_simp]
    apply (div_le_iff₀ hv).mpr
    nlinarith [mul_nonneg (mul_nonneg hC.le (Real.exp_pos 1).le) (by linarith : 0≤v-1)]
  constructor
  · intro hx
    change x ∈ Set.Icc _ t at hx
    rw [hinvhalf] at hx ⊢
    have H := mass_bound hC.le hβ' ((by omega : 0 < n)) hu (show 0 ≤ 1/v by positivity)
      hb0.le hb1 (hx.2.trans htb) (show 0 < d*(1/v) by positivity) hA hden hp (E:=0) (by
        intro y hy
        simpa using slope_diff hb1 (by linarith [hy.1, (show 0<1/v by positivity)]) hy.1 hy.2 (hx.2.trans htb) hd.le drift)
    apply H.trans
    apply mul_le_mul_of_nonneg_right _ hF
    rw [Real.exp_zero,mul_one]
    change C*A*(1+1/(2*(d*(1/v))))/v ≤ _
    rw [show 1/(2*(d*(1/v)))=v/(2*d) by field_simp]
    apply (div_le_iff₀ hv).mpr
    nlinarith [mul_nonneg (mul_nonneg hC.le hA.le) (by linarith : 0≤v-1),
      show C*A*(v/(2*d)) = (C*A*(1/(2*d)))*v by ring]
  · intro hx
    change x ∈ Set.Ioc t (xStar β-cBeta β) at hx
    have hxb := hx.2.trans (le_max_right t _)
    have H := mass_bound hC.le hβ' ((by omega : 0 < n)) hu ht0.le hb0.le hb1 hxb
      (mul_pos hd ht0) hA hden hp (E:=0) (by
        intro y hy
        simpa using slope_diff hb1 (ht0.le.trans hy.1) hy.1 hy.2 hxb hd.le drift)
    apply H.trans
    apply mul_le_mul_of_nonneg_right _ hF
    rw [Real.exp_zero,mul_one]
    exact ((div_le_one hv).mpr hKV).trans (le_max_left ..)

end DaviesPort.LeftRegions


open MFHeisGibbs DaviesMFHeis
theorem solution :
    ∃ C > (0 : ℝ), ∀ β : ℝ, 2 < β → ∃ Cβ > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m ∈ spins n,
      (2 * m / n ∈ RLeft1 n → piX β n 0 (2 * m / n) ≤
        C * (n / partition β n * Real.exp (β / 2) * (2 * m / n + 1 / n) ^ 2 *
          Real.exp (-(n * fBeta β (2 * m / n))))) ∧
      (2 * m / n ∈ RLeft2 β n → piX β n ((n : ℝ) ^ (-(1 / 2 : ℝ))) (2 * m / n) ≤
        Cβ * (n / partition β n * Real.exp (β / 2) * (2 * m / n + 1 / n) ^ 2 *
          Real.exp (-(n * fBeta β (2 * m / n))))) ∧
      (2 * m / n ∈ RLeft3 β → piX β n (xInfl β) (2 * m / n) ≤
        C * (n / partition β n * Real.exp (β / 2) * (2 * m / n + 1 / n) ^ 2 *
          Real.exp (-(n * fBeta β (2 * m / n))))) := DaviesPort.LeftRegions.proposition_D_9
