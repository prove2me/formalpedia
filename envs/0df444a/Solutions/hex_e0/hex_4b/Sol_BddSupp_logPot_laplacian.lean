-- Prove2me | solution 1 for BddSupp.logPot_laplacian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:40.849456+00:00
-- url     : https://prove2.me/submissions/78041ec8-8400-4a82-9a21-895a33179e60

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_eb.hex_95.Thm_integrableOn_ball_log_norm
public import Theorems.hex_68.hex_62.Thm_BddSupp_integrable
public import Theorems.hex_03.hex_c8.Thm_closedBall_subset_ball_sub
public import Theorems.hex_9a.hex_75.Thm_one_sub_le_norm_one_add
public import Theorems.hex_38.hex_a7.Thm_logHolo_contDiffAt
public import Theorems.hex_d2.hex_85.Thm_logHolo_laplacian
public import Theorems.hex_17.hex_9b.Thm_laplacian_logPot_of_C1
public import Theorems.hex_8f.hex_2f.Thm_abs_log_le_log_two
public import Theorems.hex_98.hex_69.Thm_laplacian_const_add

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
namespace BddSupp
theorem _root_.solution {f : ℂ → ℝ} {M ρ : ℝ} (hf : BddSupp f M ρ) {W : Set ℂ}
    (hW : IsOpen W) (hfW : ContDiffOn ℝ 1 f W) {w₀ : ℂ} (hw₀ : w₀ ∈ W) :
    ContDiffAt ℝ 2 (logPot f) w₀ ∧ Laplacian.laplacian (logPot f) w₀ = 2 * π * f w₀ := by
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW w₀ hw₀
  set δ := ε / 3 with hδdef
  have hδ : 0 < δ := by positivity
  let χ : ContDiffBump w₀ := ⟨δ, 2 * δ, hδ, by linarith⟩
  have hχW : tsupport χ ⊆ W := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by simp [χ]; linarith)).trans hεW
  set f₁ : ℂ → ℝ := fun x => χ x * f x
  set f₂ : ℂ → ℝ := fun x => (1 - χ x) * f x
  have hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => ⟨χ.nonneg, χ.le_one⟩
  -- `f₁` is `C¹` with compact support
  have hf₁ : ContDiff ℝ 1 f₁ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ W
    · exact (χ.contDiff.contDiffAt).mul (hfW.contDiffAt (hW.mem_nhds hx))
    · have hx' : x ∉ tsupport χ := fun h => hx (hχW h)
      have hev : f₁ =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
        simp [f₁, hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hf₁c : HasCompactSupport f₁ := χ.hasCompactSupport.mul_right
  have hb₁ : BddSupp f₁ M ρ := ⟨(χ.continuous.aestronglyMeasurable).mul hf.meas, fun x => by
      simp only [f₁, abs_mul]
      have := hf.bdd x
      have h0 := hχ01 x
      rw [abs_of_nonneg h0.1]
      nlinarith [abs_nonneg (f x)], fun x hx => by simp [f₁, hf.supp x hx]⟩
  have hb₂ : BddSupp f₂ M ρ := ⟨(continuous_const.sub χ.continuous).aestronglyMeasurable.mul
      hf.meas, fun x => by
      simp only [f₂, abs_mul]
      have := hf.bdd x
      have h0 := hχ01 x
      rw [abs_of_nonneg (by linarith)]
      nlinarith [abs_nonneg (f x)], fun x hx => by simp [f₂, hf.supp x hx]⟩
  -- splitting the potential
  have hlogi : ∀ (w : ℂ) {g : ℂ → ℝ} {M' ρ' : ℝ}, BddSupp g M' ρ' →
      Integrable (fun η => Real.log ‖w - η‖ * g η) := by
    intro w g M' ρ' hg
    exact hg.integrable_mul measurableSet_ball
      (integrableOn_ball_sub (integrableOn_ball_log_norm _) w) (closedBall_subset_ball_sub le_rfl)
  have hsplit : logPot f = logPot f₁ + logPot f₂ := by
    funext w
    simp only [Pi.add_apply, logPot]
    rw [← integral_add (hlogi w hb₁) (hlogi w hb₂)]
    congr 1; funext η; simp only [f₁, f₂]; ring
  -- the potential of `f₁`
  obtain ⟨h1C, h1L⟩ := laplacian_logPot_of_C1 hf₁ hf₁c
  -- the potential of `f₂` is harmonic near `w₀`
  set a : ℂ → ℂ := fun η => if ‖η - w₀‖ < δ then 0 else (w₀ - η)⁻¹
  have ha : Measurable a :=
    Measurable.ite (measurableSet_lt (measurable_norm.comp (measurable_id.sub_const w₀))
      measurable_const) measurable_const (measurable_const.sub measurable_id).inv
  have hA : ∀ η, ‖a η‖ ≤ 1 / δ := by
    intro η
    simp only [a]
    split_ifs with h
    · simp; positivity
    · rw [norm_inv, one_div]
      refine inv_anti₀ hδ ?_
      rw [norm_sub_rev]; exact not_lt.1 h
  have hrA : δ / 2 * (1 / δ) < 1 := by field_simp; norm_num
  set c₀ := ∫ η, f₂ η * Real.log ‖w₀ - η‖
  have hf₂zero : ∀ η, ‖η - w₀‖ ≤ δ → f₂ η = 0 := by
    intro η hη
    have : χ η = 1 := χ.one_of_mem_closedBall (by rw [mem_closedBall, dist_eq_norm]; exact hη)
    simp [f₂, this]
  have hloc : ∀ w ∈ ball w₀ (δ / 2), logPot f₂ w = c₀ + logHolo f₂ a w₀ w := by
    intro w hw
    have hww : ‖w - w₀‖ < δ / 2 := mem_ball_iff_norm.1 hw
    have hpt : ∀ η, Real.log ‖w - η‖ * f₂ η =
        f₂ η * Real.log ‖w₀ - η‖ + f₂ η * Real.log ‖1 + (w - w₀) * a η‖ := by
      intro η
      by_cases hη : ‖η - w₀‖ ≤ δ
      · simp [hf₂zero η hη]
      · have hη' : δ < ‖η - w₀‖ := not_le.1 hη
        have haη : a η = (w₀ - η)⁻¹ := by simp [a, not_lt.2 hη'.le]
        have hne : w₀ - η ≠ 0 := by
          intro h; rw [norm_sub_rev, h, norm_zero] at hη'; linarith
        have hne' : w - η ≠ 0 := by
          intro h
          have : ‖η - w₀‖ = ‖w - w₀‖ := by
            calc ‖η - w₀‖ = ‖(w - w₀) - (w - η)‖ := by congr 1; ring
              _ = ‖w - w₀‖ := by rw [h, sub_zero]
          linarith
        have hq : 1 + (w - w₀) * a η = (w - η) / (w₀ - η) := by
          rw [haη]; field_simp; ring
        rw [hq, norm_div, Real.log_div (norm_ne_zero_iff.2 hne') (norm_ne_zero_iff.2 hne)]
        ring
    unfold logPot logHolo
    simp_rw [hpt]
    rw [integral_add]
    · have := hb₂.integrable_mul measurableSet_ball
        (integrableOn_ball_sub (integrableOn_ball_log_norm _) w₀)
        (closedBall_subset_ball_sub le_rfl)
      simpa [mul_comm] using this
    · refine Integrable.mono' (hb₂.integrable.abs.mul_const (Real.log 2)) ?_
        (Eventually.of_forall fun η => ?_)
      · exact hb₂.meas.mul ((Real.measurable_log.comp (measurable_norm.comp
          (measurable_const.add (measurable_const.mul ha)))).aestronglyMeasurable)
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hz : ‖(w - w₀) * a η‖ ≤ 1 / 2 := by
          rw [norm_mul]
          calc ‖w - w₀‖ * ‖a η‖ ≤ (δ / 2) * (1 / δ) :=
                mul_le_mul hww.le (hA η) (norm_nonneg _) (by positivity)
            _ = 1 / 2 := by field_simp
        refine abs_log_le_log_two ?_ ?_
        · have := one_sub_le_norm_one_add (z := (w - w₀) * a η); linarith
        · calc ‖1 + (w - w₀) * a η‖ ≤ ‖(1 : ℂ)‖ + ‖(w - w₀) * a η‖ := norm_add_le _ _
            _ ≤ 2 := by rw [norm_one]; linarith
  have hw₀b : w₀ ∈ ball w₀ (δ / 2) := mem_ball_self (by positivity)
  have hev2 : logPot f₂ =ᶠ[𝓝 w₀] fun w => c₀ + logHolo f₂ a w₀ w :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hw₀b) hloc
  have h2C : ContDiffAt ℝ 2 (logPot f₂) w₀ :=
    (contDiffAt_const.add (logHolo_contDiffAt hb₂.integrable ha hA hrA hw₀b)).congr_of_eventuallyEq
      hev2
  have h2L : Laplacian.laplacian (logPot f₂) w₀ = 0 := by
    rw [(InnerProductSpace.laplacian_congr_nhds hev2).self_of_nhds,
      laplacian_const_add c₀ (logHolo_contDiffAt hb₂.integrable ha hA hrA hw₀b)]
    exact logHolo_laplacian hb₂.integrable ha hA hrA hw₀b
  -- combine
  refine ⟨hsplit ▸ (h1C.contDiffAt.add h2C), ?_⟩
  rw [hsplit, h1C.contDiffAt.laplacian_add h2C, h1L, h2L]
  have : χ w₀ = 1 := χ.one_of_mem_closedBall (mem_closedBall_self hδ.le)
  simp [f₁, this]
end BddSupp
