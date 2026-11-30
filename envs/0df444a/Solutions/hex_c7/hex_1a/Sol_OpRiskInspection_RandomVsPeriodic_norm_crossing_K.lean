-- Prove2me | solution 1 for OpRiskInspection.RandomVsPeriodic.norm_crossing_K
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:06:43.801704+00:00
-- url     : https://prove2.me/submissions/59cf2fb8-c552-45a0-9c3e-b4191378e4dd

import Mathlib
import Definitions.hex_dd.hex_1d.Def_OpRiskInspection_RandomVsPeriodic_Normalized
import Theorems.hex_21.hex_64.Thm_OpRiskInspection_RandomVsPeriodic_norm_crossing_eps

open OpRiskInspection.RandomVsPeriodic Set

namespace CKAux

lemma psiR_eq (z : ℝ) : psiR z = min z (1 + Real.log (max z 1)) := by
  unfold psiR
  split_ifs with h
  · rw [max_eq_right h, Real.log_one, add_zero, min_eq_left h]
  · push Not at h
    rw [max_eq_left h.le, min_eq_right]
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < z)
    linarith

lemma psiR_cont : Continuous psiR := by
  have : psiR = fun z => min z (1 + Real.log (max z 1)) := funext psiR_eq
  rw [this]
  refine continuous_id.min (continuous_const.add ?_)
  exact Real.continuousOn_log.comp_continuous (continuous_id.max continuous_const)
    (fun x => ne_of_gt (lt_of_lt_of_le one_pos (le_max_right x 1)))

lemma psiR_mono : Monotone psiR := by
  intro a b hab
  rw [psiR_eq, psiR_eq]
  refine min_le_min hab (by
    have h1 : (0:ℝ) < max a 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have := Real.log_le_log h1 (max_le_max hab le_rfl)
    linarith)

lemma psiR_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ psiR z := by
  rw [psiR_eq]
  refine le_min hz ?_
  have := Real.log_nonneg (le_max_right z 1)
  linarith

lemma psiR_le_log {z β : ℝ} (hzβ : z ≤ β) (hβ : 1 ≤ β) : psiR z ≤ 1 + Real.log β := by
  rw [psiR_eq]
  refine (min_le_right _ _).trans ?_
  have h1 : (0:ℝ) < max z 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have := Real.log_le_log h1 (max_le hzβ hβ)
  linarith

lemma psiR_gt {z : ℝ} (hz : 1 < z) : psiR z = 1 + Real.log z := by
  unfold psiR; rw [if_neg (not_le.2 hz)]

lemma psiR_hasDerivAt {z : ℝ} (hz : 0 < z) : ∃ g, HasDerivAt psiR g z := by
  rcases lt_trichotomy z 1 with h | h | h
  · refine ⟨1, (hasDerivAt_id z).congr_of_eventuallyEq ?_⟩
    filter_upwards [Iio_mem_nhds h] with y hy
    unfold psiR; rw [if_pos (le_of_lt hy)]; rfl
  · subst h
    refine ⟨1, ?_⟩
    have h1 : HasDerivWithinAt psiR 1 (Iic 1) 1 :=
      (hasDerivAt_id (1:ℝ)).hasDerivWithinAt.congr_of_mem
        (fun y hy => by unfold psiR; rw [if_pos (mem_Iic.1 hy)]; rfl) (Set.mem_Iic.2 le_rfl)
    have h2 : HasDerivWithinAt psiR 1 (Ici 1) 1 := by
      have hl : HasDerivAt (fun y => 1 + Real.log y) (1 / 1) 1 := by
        have := (Real.hasDerivAt_log (one_ne_zero)).const_add 1
        simpa using this
      have hl' : HasDerivAt (fun y => 1 + Real.log y) 1 1 := by simpa using hl
      refine hl'.hasDerivWithinAt.congr_of_mem (fun y hy => ?_) (Set.mem_Ici.2 le_rfl)
      rcases eq_or_lt_of_le (mem_Ici.1 hy) with h | h
      · subst h; unfold psiR; simp
      · exact psiR_gt h
    have := h1.union h2
    rw [Iic_union_Ici] at this
    exact hasDerivWithinAt_univ.1 this
  · refine ⟨1 / z, ?_⟩
    have := (Real.hasDerivAt_log (ne_of_gt hz)).const_add 1
    refine (by simpa [one_div] using this : HasDerivAt (fun y => 1 + Real.log y) (1 / z) z)
      |>.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact psiR_gt hy

/-! hInsp -/

lemma hInsp_pos {ε : ℝ} (hε : 0 < ε) : 0 < hInsp ε := by
  unfold hInsp
  have : 0 < Real.exp ε - 1 := by have := Real.add_one_lt_exp (ne_of_gt hε); linarith
  positivity

lemma hInsp_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : hInsp b ≤ hInsp a := by
  unfold hInsp
  have : 0 < Real.exp a - 1 := by have := Real.add_one_lt_exp (ne_of_gt ha); linarith
  apply one_div_le_one_div_of_le this
  have := Real.exp_le_exp.2 hab
  linarith

lemma hInsp_cont : ContinuousOn hInsp (Ioi 0) := by
  unfold hInsp
  refine continuousOn_const.div (by fun_prop) (fun x hx => ?_)
  have hx' : 0 < x := hx
  have := Real.add_one_lt_exp (ne_of_gt hx'); linarith

lemma hInsp_hasDerivAt {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt hInsp (-(Real.exp ε) / (Real.exp ε - 1) ^ 2) ε := by
  have hne : Real.exp ε - 1 ≠ 0 := by
    have := Real.add_one_lt_exp (ne_of_gt hε); linarith
  have e : hInsp = fun x => (Real.exp x - 1)⁻¹ := by funext x; simp [hInsp]
  rw [e]
  exact ((Real.hasDerivAt_exp ε).sub_const 1).inv hne

lemma hInsp_large {T : ℝ} (hT : 0 < T) : ∃ a, 0 < a ∧ ∀ ε, 0 < ε → ε ≤ a → T ≤ hInsp ε := by
  refine ⟨Real.log (1 + 1 / T), Real.log_pos (by have : 0 < 1/T := (by positivity); linarith),
    fun ε hε hεa => ?_⟩
  unfold hInsp
  have h1 : 0 < Real.exp ε - 1 := by have := Real.add_one_lt_exp (ne_of_gt hε); linarith
  have h2 : Real.exp ε ≤ 1 + 1 / T := by
    calc Real.exp ε ≤ Real.exp (Real.log (1 + 1 / T)) := Real.exp_le_exp.2 hεa
      _ = 1 + 1 / T := Real.exp_log (by positivity)
  rw [le_div_iff₀ h1]
  have : T * (Real.exp ε - 1) ≤ T * (1 / T) := by
    apply mul_le_mul_of_nonneg_left _ hT.le; linarith
  rw [mul_one_div_cancel (ne_of_gt hT)] at this
  linarith

lemma hInsp_log (k : ℝ) (hk : 0 < k) : hInsp (Real.log (1 + k)) = 1 / k := by
  unfold hInsp; rw [Real.exp_log (by linarith)]; ring_nf

/-! phi = ε/(e^ε-1) -/

lemma expm1_pos {ε : ℝ} (hε : 0 < ε) : 0 < Real.exp ε - 1 := by
  have := Real.add_one_lt_exp (ne_of_gt hε); linarith

lemma phi_eq {ε : ℝ} : ε / (Real.exp ε - 1) = ε * hInsp ε := by
  unfold hInsp; ring

lemma phi_le_one {ε : ℝ} (hε : 0 < ε) : ε / (Real.exp ε - 1) ≤ 1 := by
  rw [div_le_one (expm1_pos hε)]; have := Real.add_one_le_exp ε; linarith

lemma phi_nonneg {ε : ℝ} (hε : 0 < ε) : 0 ≤ ε / (Real.exp ε - 1) :=
  div_nonneg hε.le (expm1_pos hε).le

lemma phi_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    y / (Real.exp y - 1) ≤ x / (Real.exp x - 1) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have key := convexOn_exp.secant_mono (a := 0) (x := x) (y := y) (mem_univ _) (mem_univ _)
    (mem_univ _) (ne_of_gt hx) (ne_of_gt hy) hxy
  simp only [Real.exp_zero, sub_zero] at key
  have h1 := expm1_pos hx
  have h2 := expm1_pos hy
  rw [div_le_div_iff₀ hx hy] at key
  rw [div_le_div_iff₀ h2 h1]
  linarith

lemma phi_le_two_div {M : ℝ} (hM : 0 < M) : M / (Real.exp M - 1) ≤ 2 / M := by
  have h := Real.quadratic_le_exp_of_nonneg hM.le
  have h1 := expm1_pos hM
  rw [div_le_div_iff₀ h1 hM]
  nlinarith

lemma sfrac_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-! costR -/

lemma costR_cont (β : ℝ) : ContinuousOn (costR β) (Ioi 0) := by
  unfold costR
  refine psiR_cont.comp_continuousOn (continuousOn_const.mul (continuousOn_id.div
    (continuousOn_const.add continuousOn_id) (fun x hx => ?_)))
  have : (0:ℝ) < x := hx
  exact ne_of_gt (by change (0:ℝ) < 1 + x; linarith)

lemma costR_mono {β : ℝ} (hβ : 0 < β) : MonotoneOn (costR β) (Ioi 0) := by
  intro a ha b _ hab
  unfold costR
  exact psiR_mono (mul_le_mul_of_nonneg_left (sfrac_mono ha hab) hβ.le)

lemma costR_nonneg {β : ℝ} (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) : 0 ≤ costR β ε := by
  have h1 : 0 < 1 + ε := by linarith
  unfold costR; exact psiR_nonneg (by positivity)

lemma costR_le {β : ℝ} (hβ : 1 < β) {ε : ℝ} (hε : 0 < ε) : costR β ε ≤ 1 + Real.log β := by
  unfold costR
  apply psiR_le_log _ hβ.le
  have : ε / (1 + ε) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  nlinarith

lemma costR_deriv (β : ℝ) (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) : ∃ g, HasDerivAt (costR β) g ε := by
  have h1 : 0 < 1 + ε := by linarith
  have hz : 0 < β * (ε / (1 + ε)) := by positivity
  obtain ⟨g, hg⟩ := psiR_hasDerivAt hz
  have hin : HasDerivAt (fun x => β * (x / (1 + x))) (β * ((1 * (1 + ε) - ε * 1) / (1 + ε) ^ 2)) ε :=
    ((hasDerivAt_id ε).div ((hasDerivAt_id ε).const_add 1) (ne_of_gt (by change (0:ℝ) < 1 + ε; linarith))).const_mul β
  exact ⟨_, hg.comp ε hin⟩

lemma costR_tail {β : ℝ} (hβ : 1 < β) {k : ℝ} (hk : 0 < k) :
    ∃ εs M, 0 < εs ∧ εs ≤ M ∧ costR β εs + k * hInsp εs < costR β M := by
  set εs := max (8 * k + 8) (2 / (β - 1)) with hεs_def
  have hβ1 : 0 < β - 1 := by linarith
  have h8 : 8 * k + 8 ≤ εs := le_max_left _ _
  have h2 : 2 / (β - 1) ≤ εs := le_max_right _ _
  have hεs : 0 < εs := by linarith
  set M := 4 * (1 + εs) with hM_def
  have hM : 0 < M := by positivity
  refine ⟨εs, M, hεs, by linarith, ?_⟩
  have hzs : 1 < β * (εs / (1 + εs)) := by
    have : 2 ≤ εs * (β - 1) := by rwa [div_le_iff₀ hβ1] at h2
    rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]; nlinarith
  have hzM : β * (εs / (1 + εs)) ≤ β * (M / (1 + M)) :=
    mul_le_mul_of_nonneg_left (sfrac_mono hεs (by linarith)) (by linarith)
  unfold costR
  rw [psiR_gt hzs, psiR_gt (lt_of_lt_of_le hzs hzM)]
  -- k h εs < 1/(4(1+εs))
  have hexp := Real.quadratic_le_exp_of_nonneg hεs.le
  have he1 := expm1_pos hεs
  have hkh : k * hInsp εs < 1 / (4 * (1 + εs)) := by
    unfold hInsp
    rw [mul_one_div, div_lt_div_iff₀ he1 (by positivity)]
    nlinarith
  -- log ratio
  have hpos_s : 0 < β * (εs / (1 + εs)) := by linarith
  have hpos_M : 0 < β * (M / (1 + M)) := lt_of_lt_of_le hpos_s hzM
  have hlog : 1 - β * (εs / (1 + εs)) / (β * (M / (1 + M))) ≤
      Real.log (β * (M / (1 + M))) - Real.log (β * (εs / (1 + εs))) := by
    rw [← Real.log_div (ne_of_gt hpos_M) (ne_of_gt hpos_s)]
    have := Real.one_sub_inv_le_log_of_pos (div_pos hpos_M hpos_s)
    rwa [inv_div] at this
  have hratio : 1 - β * (εs / (1 + εs)) / (β * (M / (1 + M))) ≥ 3 / (4 * (1 + εs)) := by
    have e : β * (εs / (1 + εs)) / (β * (M / (1 + M))) = εs * (1 + M) / ((1 + εs) * M) := by
      field_simp
    rw [e, hM_def]
    rw [ge_iff_le, div_le_iff₀ (by positivity)]
    have h1 : 0 < (1 + εs) * (4 * (1 + εs)) := by positivity
    rw [sub_mul, div_mul_eq_mul_div, mul_comm ((1:ℝ) + εs) (4 * (1 + εs))]
    rw [show εs * (1 + 4 * (1 + εs)) * (4 * (1 + εs)) / (4 * (1 + εs) * (1 + εs)) =
      εs * (1 + 4 * (1 + εs)) / (1 + εs) by field_simp]
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
    nlinarith
  have : 1 / (4 * (1 + εs)) < 3 / (4 * (1 + εs)) := by
    apply div_lt_div_of_pos_right (by norm_num) (by positivity)
  linarith

/-! costD -/

lemma cost0D_cont (β : ℝ) : ContinuousOn (cost0D β) (Ioi 0) := by
  unfold cost0D
  refine continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.div (by fun_prop)
    (fun x hx => ne_of_gt (expm1_pos hx))))

lemma costAD_cont (β : ℝ) : ContinuousOn (costAD β) (Ioi 0) := by
  unfold costAD
  refine (continuousOn_const.sub (continuousOn_id.div (by fun_prop)
    (fun x hx => ne_of_gt (expm1_pos hx)))).add (psiR_cont.comp_continuousOn (by fun_prop))

lemma costD_cont (β : ℝ) : ContinuousOn (costD β) (Ioi 0) := by
  unfold costD; exact (cost0D_cont β).inf (costAD_cont β)

lemma costD_mono {β : ℝ} (hβ : 0 < β) : MonotoneOn (costD β) (Ioi 0) := by
  intro a ha b _ hab
  have ha' : (0:ℝ) < a := ha
  have hphi := phi_anti ha' hab
  unfold costD cost0D costAD
  refine min_le_min (by nlinarith) ?_
  have : β * (1 - Real.exp (-a)) / 2 ≤ β * (1 - Real.exp (-b)) / 2 := by
    have := Real.exp_le_exp.2 (neg_le_neg hab)
    have : β * (1 - Real.exp (-a)) ≤ β * (1 - Real.exp (-b)) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ.le
    linarith
  have := psiR_mono this
  linarith

lemma costD_nonneg {β : ℝ} (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) : 0 ≤ costD β ε := by
  have h1 := phi_le_one hε
  unfold costD cost0D costAD
  refine le_min (by nlinarith) ?_
  have : 0 ≤ β * (1 - Real.exp (-ε)) / 2 := by
    have : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have : 0 ≤ β * (1 - Real.exp (-ε)) := mul_nonneg hβ.le (by linarith)
    linarith
  have := psiR_nonneg this
  linarith

lemma costD_tail {β : ℝ} (hβ : 1 < β) {k : ℝ} (hk : 0 < k) :
    ∃ εs M, 0 < εs ∧ εs ≤ M ∧ costD β εs + k * hInsp εs < costD β M := by
  set εs := k + 1 with hεs_def
  have hεs : 0 < εs := by linarith
  set θ := hInsp εs with hθ
  have hθp : 0 < θ := hInsp_pos hεs
  set M := εs + 2 * β / θ + 1 with hM_def
  have hβ0 : 0 < β := by linarith
  have h2βθ : 0 < 2 * β / θ := by positivity
  have hM : 0 < M := by linarith
  refine ⟨εs, M, hεs, by linarith, ?_⟩
  have hphiM : β * (M / (Real.exp M - 1)) < θ := by
    have h1 := phi_le_two_div hM
    have h2 : 2 / M < θ / β := by
      rw [div_lt_div_iff₀ hM hβ0]
      have : 2 * β < θ * M := by
        have : 2 * β / θ < M := by linarith
        rw [div_lt_iff₀ hθp] at this; linarith
      linarith
    have := lt_of_le_of_lt h1 h2
    rw [lt_div_iff₀ hβ0] at this; linarith
  have hphiM' : M / (Real.exp M - 1) < θ := by
    have : M / (Real.exp M - 1) ≤ β * (M / (Real.exp M - 1)) := by
      have := phi_nonneg hM; nlinarith
    linarith
  have hφs : εs / (Real.exp εs - 1) = εs * θ := phi_eq
  unfold costD
  refine lt_min ?_ ?_
  · have hmn := min_le_left (cost0D β εs) (costAD β εs)
    refine lt_of_le_of_lt (by linarith : min (cost0D β εs) (costAD β εs) + k * hInsp εs ≤
      cost0D β εs + k * hInsp εs) ?_
    unfold cost0D
    rw [hφs]
    have : 1 ≤ β * εs - k := by rw [hεs_def]; nlinarith
    nlinarith
  · have hmn := min_le_right (cost0D β εs) (costAD β εs)
    refine lt_of_le_of_lt (by linarith : min (cost0D β εs) (costAD β εs) + k * hInsp εs ≤
      costAD β εs + k * hInsp εs) ?_
    unfold costAD
    rw [hφs]
    have hps : psiR (β * (1 - Real.exp (-εs)) / 2) ≤ psiR (β * (1 - Real.exp (-M)) / 2) := by
      apply psiR_mono
      have := Real.exp_le_exp.2 (neg_le_neg (show εs ≤ M by linarith))
      have : β * (1 - Real.exp (-εs)) ≤ β * (1 - Real.exp (-M)) :=
        mul_le_mul_of_nonneg_left (by linarith) hβ0.le
      linarith
    have : εs * θ - k * θ = θ := by rw [hεs_def]; ring
    linarith

/-! minimizers -/

lemma exists_min (G : ℝ → ℝ) (hc : ContinuousOn G (Ioi 0)) (hmono : MonotoneOn G (Ioi 0))
    (h0 : ∀ ε, 0 < ε → 0 ≤ G ε) {k : ℝ} (hk : 0 < k) (εs M : ℝ) (hεs : 0 < εs) (hM : εs ≤ M)
    (hlt : G εs + k * hInsp εs < G M) :
    ∃ e, 0 < e ∧ ∀ ε, 0 < ε → G e + k * hInsp e ≤ G ε + k * hInsp ε := by
  have hFs : 0 < G εs + k * hInsp εs := by
    have := h0 εs hεs; have := hInsp_pos hεs; positivity
  obtain ⟨a, ha, hA⟩ := hInsp_large (T := (G εs + k * hInsp εs) / k + 1) (by positivity)
  have hkT : k * ((G εs + k * hInsp εs) / k + 1) = G εs + k * hInsp εs + k := by
    field_simp
  have haεs : a < εs := by
    by_contra hcon
    push Not at hcon
    have h1 := hA εs hεs hcon
    have h2 := mul_le_mul_of_nonneg_left h1 hk.le
    rw [hkT] at h2
    have := h0 εs hεs
    linarith
  have hsub : Icc a M ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le ha hx.1
  have hcont : ContinuousOn (fun ε => G ε + k * hInsp ε) (Icc a M) :=
    (hc.mono hsub).add (continuousOn_const.mul (hInsp_cont.mono hsub))
  obtain ⟨e, he, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith)) hcont
  have hmin' := isMinOn_iff.1 hmin
  have hFe : G e + k * hInsp e ≤ G εs + k * hInsp εs := hmin' εs ⟨haεs.le, hM⟩
  refine ⟨e, lt_of_lt_of_le ha he.1, fun ε hε => ?_⟩
  rcases le_or_gt ε a with h1 | h1
  · have h3 := mul_le_mul_of_nonneg_left (hA ε hε h1) hk.le
    rw [hkT] at h3
    have := h0 ε hε
    linarith
  rcases le_or_gt ε M with h2 | h2
  · exact hmin' ε ⟨h1.le, h2⟩
  · have h4 : G M ≤ G ε := hmono (show (0:ℝ) < M by linarith) hε h2.le
    have := hInsp_pos hε
    have : 0 ≤ k * hInsp ε := by positivity
    linarith

lemma no_two_min (G : ℝ → ℝ) {e g : ℝ} (he : 0 < e) (hG : HasDerivAt G g e) {k1 k2 : ℝ}
    (hne : k1 ≠ k2)
    (h1 : ∀ ε, 0 < ε → G e + k1 * hInsp e ≤ G ε + k1 * hInsp ε)
    (h2 : ∀ ε, 0 < ε → G e + k2 * hInsp e ≤ G ε + k2 * hInsp ε) : False := by
  have hd := hInsp_hasDerivAt he
  have d1 : g + k1 * (-(Real.exp e) / (Real.exp e - 1) ^ 2) = 0 :=
    ((isMinOn_iff.2 (fun x hx => h1 x hx)).isLocalMin (Ioi_mem_nhds he)).hasDerivAt_eq_zero
      (hG.add (hd.const_mul k1))
  have d2 : g + k2 * (-(Real.exp e) / (Real.exp e - 1) ^ 2) = 0 :=
    ((isMinOn_iff.2 (fun x hx => h2 x hx)).isLocalMin (Ioi_mem_nhds he)).hasDerivAt_eq_zero
      (hG.add (hd.const_mul k2))
  have hD : -(Real.exp e) / (Real.exp e - 1) ^ 2 ≠ 0 := by
    have := expm1_pos he
    have := Real.exp_pos e
    apply div_ne_zero (by linarith) (by positivity)
  have : (k1 - k2) * (-(Real.exp e) / (Real.exp e - 1) ^ 2) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact hne (by linarith)
  · exact hD h

end CKAux

open CKAux in
theorem solution (β : ℝ) (hβ : 1 < β) :
    ∃ k₀ : ℝ,
      (∀ k, 0 < k → k < k₀ → ∃ ε, 0 < ε ∧ ∀ ε', 0 < ε' →
        costD β ε + k * hInsp ε < costR β ε' + k * hInsp ε') ∧
      (∀ k, 0 < k → k₀ < k → ∃ ε, 0 < ε ∧ ∀ ε', 0 < ε' →
        costR β ε + k * hInsp ε < costD β ε' + k * hInsp ε') := by
  have hβ0 : 0 < β := by linarith
  have minR : ∀ k, 0 < k → ∃ e, 0 < e ∧ ∀ ε, 0 < ε →
      costR β e + k * hInsp e ≤ costR β ε + k * hInsp ε := by
    intro k hk
    obtain ⟨εs, M, hεs, hM, hlt⟩ := costR_tail hβ hk
    exact exists_min (costR β) (costR_cont β) (costR_mono hβ0)
      (fun ε hε => costR_nonneg hβ0 hε) hk εs M hεs hM hlt
  have minD : ∀ k, 0 < k → ∃ e, 0 < e ∧ ∀ ε, 0 < ε →
      costD β e + k * hInsp e ≤ costD β ε + k * hInsp ε := by
    intro k hk
    obtain ⟨εs, M, hεs, hM, hlt⟩ := costD_tail hβ hk
    exact exists_min (costD β) (costD_cont β) (costD_mono hβ0)
      (fun ε hε => costD_nonneg hβ0 hε) hk εs M hεs hM hlt
  obtain ⟨⟨εh, hεh, hcross0⟩, hP⟩ := norm_crossing_eps β hβ
  set S : Set ℝ := {k | 0 < k ∧ ∃ ε, 0 < ε ∧ ∀ ε', 0 < ε' →
    costR β ε + k * hInsp ε ≤ costD β ε' + k * hInsp ε'} with hS
  have weak : ∀ k1 k2, k1 ∈ S → k1 < k2 → ∃ ε, 0 < ε ∧ ∀ ε', 0 < ε' →
      costR β ε + k2 * hInsp ε < costD β ε' + k2 * hInsp ε' := by
    rintro k1 k2 ⟨hk1, εw, hεw, hw⟩ hlt
    have hk2 : 0 < k2 := by linarith
    obtain ⟨e1, he1, hm1⟩ := minR k1 hk1
    have hcr : costR β e1 ≤ costD β e1 := by
      have := (hm1 εw hεw).trans (hw e1 he1); linarith
    obtain ⟨e2, he2, hm2⟩ := minR k2 hk2
    obtain ⟨eD, heD, hmD⟩ := minD k2 hk2
    refine ⟨e2, he2, fun ε' hε' => lt_of_lt_of_le ?_ (hmD ε' hε')⟩
    rcases le_or_gt eD e1 with h | h
    · have hstrict : costR β e2 + k2 * hInsp e2 < costR β e1 + k2 * hInsp e1 := by
        rcases lt_or_eq_of_le (hm2 e1 he1) with h' | h'
        · exact h'
        · exfalso
          obtain ⟨g, hg⟩ := costR_deriv β hβ0 he1
          exact no_two_min (costR β) he1 hg (ne_of_lt hlt) hm1
            (fun ε hε => h' ▸ hm2 ε hε)
      have hA : costR β e1 + k1 * hInsp e1 ≤ costD β eD + k1 * hInsp eD :=
        (hm1 εw hεw).trans (hw eD heD)
      have hh : hInsp e1 ≤ hInsp eD := hInsp_anti heD h
      have : 0 ≤ (k2 - k1) * (hInsp eD - hInsp e1) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    · have := hP e1 eD he1 h hcr
      have := hm2 eD heD
      linarith
  have hB : BddBelow S := ⟨0, fun k hk => hk.1.le⟩
  have hne : S.Nonempty := by
    have hh := hInsp_pos hεh
    have hlogβ : 0 < Real.log β := Real.log_pos hβ
    set k := (2 + Real.log β) / hInsp εh with hk_def
    have hk : 0 < k := by positivity
    have hkh : k * hInsp εh = 2 + Real.log β := by rw [hk_def]; field_simp
    obtain ⟨e, he, hm⟩ := minR k hk
    refine ⟨k, hk, e, he, fun ε' hε' => ?_⟩
    have hle1 : costR β e + k * hInsp e ≤ 2 + Real.log β := by
      have h1 := hm (Real.log (1 + k)) (Real.log_pos (by linarith))
      rw [hInsp_log k hk, mul_one_div_cancel (ne_of_gt hk)] at h1
      have := costR_le hβ (Real.log_pos (by linarith : 1 < 1 + k))
      linarith
    rcases le_or_gt εh ε' with h | h
    · have hRD : costR β ε' ≤ costD β ε' := by
        rcases eq_or_lt_of_le h with h' | h'
        · rw [← h']; exact hcross0
        · exact (hP εh ε' hεh h' hcross0).le
      have := hm ε' hε'
      linarith
    · have h1 := hInsp_anti hε' h.le
      have h2 := costD_nonneg hβ0 hε'
      have h3 : k * hInsp εh ≤ k * hInsp ε' := mul_le_mul_of_nonneg_left h1 hk.le
      linarith
  refine ⟨sInf S, ?_, ?_⟩
  · intro k hk hlt
    have hkS : k ∉ S := fun hmem => absurd (csInf_le hB hmem) (not_le.2 hlt)
    obtain ⟨e, he, hm⟩ := minD k hk
    refine ⟨e, he, fun ε' hε' => ?_⟩
    by_contra hcon
    push Not at hcon
    exact hkS ⟨hk, ε', hε', fun ε'' h'' => hcon.trans (hm ε'' h'')⟩
  · intro k hk hlt
    obtain ⟨k1, hk1S, hk1lt⟩ := exists_lt_of_csInf_lt hne hlt
    exact weak k1 k hk1S hk1lt
