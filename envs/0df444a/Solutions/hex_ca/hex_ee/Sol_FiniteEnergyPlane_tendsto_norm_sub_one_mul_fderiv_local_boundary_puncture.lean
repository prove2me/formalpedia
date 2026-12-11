-- Prove2me | solution 1 for FiniteEnergyPlane.tendsto_norm_sub_one_mul_fderiv_local_boundary_puncture
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T10:29:04.80376+00:00
-- url     : https://prove2.me/submissions/c692ff3d-62d0-4d74-b2dc-19d2771d6a4d

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_2d.hex_0e.Thm_FiniteEnergyPlane_eventually_norm_fderiv_lt_halfStrip
import Theorems.hex_a7.hex_6d.Thm_FiniteEnergyPlane_norm_fderiv_comp_of_differentiableAt
import Theorems.hex_19.hex_a4.Thm_FiniteEnergyPlane_gradNorm_comp_of_differentiableAt
import Theorems.hex_68.hex_ac.Thm_FiniteEnergyPlane_energy_comp_of_injOn
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_29.hex_32.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_of_differentiableAt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem tendsto_norm_sub_one_mul_fderiv_local_boundary_puncture_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (r : ℝ) (hr : 0 < r) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u ((closedBall 0 1 ∩ ball 1 r) \ {1}))
    (hu₀ : ∀ z ∈ (closedBall 0 1 ∩ ball 1 r) \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball 1 r) u)
    (hE : energy H (ball 0 1 ∩ ball 1 r) u < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball 1 r, z ≠ 1 → u z ∈ e '' K)
    (hG : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < s →
      ‖z - 1‖ * gradNorm H u z ≤ C) :
    Tendsto (fun z => ‖z - 1‖ * ‖fderiv ℝ u z‖) (𝓝[ball 0 1] 1) (𝓝 0) := by
  classical
  obtain ⟨rG, hrG, C, hC⟩ := hG
  set r₁ : ℝ := min r rG with hr₁
  have hr₁pos : 0 < r₁ := lt_min hr hrG
  obtain ⟨hAC, hprojs, haCs, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  -- the Möbius map from the upper half-plane to the disk
  set m : ℂ → ℂ := fun w => (Complex.I - w) / (Complex.I + w) with hm
  set Hc : Set ℂ := {z : ℂ | 0 ≤ z.im} with hHc
  set Hp : Set ℂ := {z : ℂ | 0 < z.im} with hHp
  have hnsq : ∀ w : ℂ, ‖Complex.I + w‖ ^ 2 - ‖Complex.I - w‖ ^ 2 = 4 * w.im := fun w => by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
      Complex.I_im]
    ring
  have hden : ∀ w : ℂ, 0 ≤ w.im → Complex.I + w ≠ 0 := fun w hw h => by
    have := congrArg Complex.im h
    simp at this; linarith
  have hnI : ∀ w : ℂ, 0 ≤ w.im → 0 < ‖Complex.I + w‖ := fun w hw => norm_pos_iff.2 (hden w hw)
  have hmn : ∀ w : ℂ, ‖m w‖ = ‖Complex.I - w‖ / ‖Complex.I + w‖ := fun w => by
    simp only [hm, norm_div]
  have hmle : ∀ w : ℂ, 0 ≤ w.im → ‖m w‖ ≤ 1 := fun w hw => by
    rw [hmn w, div_le_one (hnI w hw)]
    have h := hnsq w
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
  have hmlt : ∀ w : ℂ, 0 < w.im → ‖m w‖ < 1 := fun w hw => by
    rw [hmn w, div_lt_one (hnI w hw.le)]
    have h := hnsq w
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
  have hmne : ∀ w : ℂ, 0 ≤ w.im → w ≠ 0 → m w ≠ 1 := fun w hw hw0 h => by
    rw [hm, div_eq_one_iff_eq (hden w hw)] at h
    apply hw0
    linear_combination (-(1 : ℂ) / 2) * h
  have hmdiff : ∀ w : ℂ, 0 ≤ w.im → HasDerivAt m
      ((-1 * (Complex.I + w) - (Complex.I - w) * 1) / (Complex.I + w) ^ 2) w := fun w hw => by
    have h1 : HasDerivAt (fun x : ℂ => Complex.I - x) (-1) w := by
      exact ((hasDerivAt_const w Complex.I).sub (hasDerivAt_id' w)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℂ => Complex.I + x) 1 w := by
      exact ((hasDerivAt_const w Complex.I).add (hasDerivAt_id' w)).congr_deriv (by ring)
    exact h1.div h2 (hden w hw)
  have hminj : Set.InjOn m Hp := by
    intro w₁ hw₁ w₂ hw₂ h
    have h1 := hden w₁ (le_of_lt hw₁)
    have h2 := hden w₂ (le_of_lt hw₂)
    simp only [hm] at h
    rw [div_eq_div_iff h1 h2] at h
    have : (2 * Complex.I) * (w₂ - w₁) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h3 | h3
    · simp at h3
    · exact (sub_eq_zero.1 h3).symm
  set Dl : Set ℂ := (closedBall 0 1 ∩ ball 1 r) \ {1} with hDl
  have hBo : IsOpen (ball (0 : ℂ) 1 ∩ ball 1 r) := isOpen_ball.inter isOpen_ball
  have hballD : ball (0 : ℂ) 1 ∩ ball 1 r ⊆ Dl := fun z hz =>
    ⟨⟨ball_subset_closedBall hz.1, hz.2⟩, fun h => by
      rw [Set.mem_singleton_iff] at h; have := hz.1; rw [h] at this; simp at this⟩
  have hdA : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball 1 r,
      DifferentiableAt ℝ (fun y => aCoord H (u y)) z := by
    intro z hz
    have h := (haCs.comp hu fun y hy => hu₀ y hy).differentiableOn (by simp)
    exact (h z (hballD hz)).differentiableAt
      (Filter.mem_of_superset (hBo.mem_nhds hz) hballD)
  have hdP : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball 1 r,
      DifferentiableAt ℝ (fun y => proj H (u y)) z := by
    intro z hz
    have h := (hprojs.comp hu fun y hy => hu₀ y hy).differentiableOn (by simp)
    exact (h z (hballD hz)).differentiableAt
      (Filter.mem_of_superset (hBo.mem_nhds hz) hballD)
  have hdU : ∀ z ∈ ball (0 : ℂ) 1 ∩ ball 1 r, DifferentiableAt ℝ u z := fun z hz =>
    (hu.differentiableOn (by simp) z (hballD hz)).differentiableAt
      (Filter.mem_of_superset (hBo.mem_nhds hz) hballD)
  -- the exponential maps the strip into the closed upper half-plane
  have hexpim : ∀ σ : ℂ, (Complex.exp σ).im = Real.exp σ.re * Real.sin σ.im := fun σ => by
    rw [Complex.exp_im]
  have hexpc : ∀ σ : ℂ, 0 ≤ σ.im → σ.im ≤ π → 0 ≤ (Complex.exp σ).im := fun σ h0 h1 => by
    rw [hexpim]; exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1)
  have hexpp : ∀ σ : ℂ, 0 < σ.im → σ.im < π → 0 < (Complex.exp σ).im := fun σ h0 h1 => by
    rw [hexpim]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h0 h1)
  have hexpinj : Set.InjOn Complex.exp {σ : ℂ | 0 < σ.im ∧ σ.im < π} := by
    intro σ₁ h₁ σ₂ h₂ h
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have him : σ₁.im = σ₂.im + (k : ℝ) * (2 * π) := by
      rw [hk]; simp [Complex.add_im, Complex.mul_im]
    have hk0 : k = 0 := by
      have hb1 : (k : ℝ) * (2 * π) < π := by linarith [h₁.1, h₁.2, h₂.1, h₂.2]
      have hb2 : -π < (k : ℝ) * (2 * π) := by linarith [h₁.1, h₁.2, h₂.1, h₂.2]
      have hk1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have hk2 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
      have : k < 1 := by exact_mod_cast hk1
      have : -1 < k := by exact_mod_cast hk2
      omega
    rw [hk, hk0]; simp
  -- the transferred map on the strip
  set Φ : ℂ → ℂ := fun σ => m (Complex.exp σ) with hΦ
  set v : ℂ → V 1 := fun σ => u (Φ σ) with hv
  have hΦd : ∀ σ : ℂ, 0 ≤ σ.im → σ.im ≤ π →
      HasDerivAt Φ (((-1 * (Complex.I + Complex.exp σ) - (Complex.I - Complex.exp σ) * 1) /
        (Complex.I + Complex.exp σ) ^ 2) * Complex.exp σ) σ := fun σ h0 h1 =>
    (hmdiff _ (hexpc σ h0 h1)).comp σ (Complex.hasDerivAt_exp σ)
  -- key identity: ‖Φ'(σ)‖ · ‖I + e^σ‖ = ‖Φ σ - 1‖
  have hΦ1 : ∀ σ : ℂ, 0 ≤ σ.im → σ.im ≤ π →
      Φ σ - 1 = -2 * Complex.exp σ / (Complex.I + Complex.exp σ) := fun σ h0 h1 => by
    have hw0 := hden _ (hexpc σ h0 h1)
    simp only [hΦ, hm]; field_simp; ring
  have hkey : ∀ σ : ℂ, 0 ≤ σ.im → σ.im ≤ π →
      ‖deriv Φ σ‖ * ‖Complex.I + Complex.exp σ‖ = ‖Φ σ - 1‖ := fun σ h0 h1 => by
    have hw0 := hden _ (hexpc σ h0 h1)
    rw [(hΦd σ h0 h1).deriv, hΦ1 σ h0 h1]
    have hrw : ((-1 * (Complex.I + Complex.exp σ) - (Complex.I - Complex.exp σ) * 1) /
        (Complex.I + Complex.exp σ) ^ 2) * Complex.exp σ =
        (-2 * Complex.exp σ / (Complex.I + Complex.exp σ)) *
          (Complex.I / (Complex.I + Complex.exp σ)) := by
      field_simp; ring
    rw [hrw, norm_mul, mul_assoc, norm_div Complex.I, Complex.norm_I,
      one_div_mul_cancel (norm_ne_zero_iff.2 hw0), mul_one]
  -- choice of the end of the strip
  set δ₀ : ℝ := min (r₁ / 8) (1 / 2) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min (by linarith) (by norm_num)
  set s₀ : ℝ := Real.log δ₀ with hs₀
  have hsmall : ∀ σ : ℂ, σ.re < s₀ → ‖Complex.exp σ‖ < δ₀ := fun σ hσ => by
    rw [Complex.norm_exp]
    calc Real.exp σ.re < Real.exp s₀ := Real.exp_lt_exp.2 hσ
      _ = δ₀ := Real.exp_log hδ₀pos
  have hIw : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → 1 / 2 ≤ ‖Complex.I + w‖ ∧ ‖Complex.I + w‖ ≤ 2 := by
    intro w hw
    constructor
    · have h := norm_sub_norm_le Complex.I (-w)
      simp only [sub_neg_eq_add, norm_neg, Complex.norm_I] at h
      linarith
    · have h := norm_add_le Complex.I w
      rw [Complex.norm_I] at h
      linarith
  -- the end of the strip lands near `1`
  have hΦr' : ∀ σ : ℂ, 0 ≤ σ.im → σ.im ≤ π → σ.re < s₀ → ‖Φ σ - 1‖ < r₁ := by
    intro σ h0 h1 hs
    have hw := hsmall σ hs
    have hwh : ‖Complex.exp σ‖ ≤ 1 / 2 := hw.le.trans (min_le_right _ _)
    obtain ⟨hI1, -⟩ := hIw _ hwh
    have : ‖Complex.exp σ‖ < r₁ / 8 := hw.trans_le (min_le_left _ _)
    have hpos : 0 < ‖Complex.I + Complex.exp σ‖ := by linarith
    rw [hΦ1 σ h0 h1, norm_div, norm_mul, div_lt_iff₀ hpos]
    have h2 : ‖(-2 : ℂ)‖ = 2 := by simp
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left hI1 hr₁pos.le]
  have hΦball : ∀ σ : ℂ, 0 ≤ σ.im → σ.im ≤ π → σ.re < s₀ → Φ σ ∈ ball (1 : ℂ) r :=
    fun σ h0 h1 hs => by
      rw [mem_ball, dist_eq_norm]
      exact (hΦr' σ h0 h1 hs).trans_le (min_le_left _ _)
  have hΦD : ∀ σ : ℂ, 0 ≤ σ.im → σ.im ≤ π → σ.re < s₀ → Φ σ ∈ Dl := fun σ h0 h1 hs =>
    ⟨⟨mem_closedBall_zero_iff.2 (hmle _ (hexpc σ h0 h1)), hΦball σ h0 h1 hs⟩,
      hmne _ (hexpc σ h0 h1) (Complex.exp_ne_zero σ)⟩
  have hΦB : ∀ σ : ℂ, 0 < σ.im → σ.im < π → σ.re < s₀ → Φ σ ∈ ball (0 : ℂ) 1 ∩ ball 1 r :=
    fun σ h0 h1 hs => ⟨mem_ball_zero_iff.2 (hmlt _ (hexpp σ h0 h1)),
      hΦball σ h0.le h1.le hs⟩
  -- hypotheses of the half-strip lemma
  have hvs : ContDiffOn ℝ ∞ v {z | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < s₀} := by
    have hmcd : ContDiffOn ℂ ∞ m Hc :=
      (contDiffOn_const.sub contDiffOn_id).div (contDiffOn_const.add contDiffOn_id)
        fun w hw => hden w hw
    have hΦcd : ContDiffOn ℂ ∞ Φ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ π ∧ z.re < s₀} :=
      hmcd.comp Complex.contDiff_exp.contDiffOn fun σ hσ => hexpc σ hσ.1 hσ.2.1
    exact hu.comp (hΦcd.restrict_scalars ℝ) fun σ hσ => hΦD σ hσ.1 hσ.2.1 hσ.2.2
  have hv0 : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ π → z.re < s₀ → v z ≠ 0 :=
    fun z h0 h1 hs => hu₀ _ (hΦD z h0 h1 hs)
  have hvhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J)
      {z | 0 < z.im ∧ z.im < π ∧ z.re < s₀} v :=
    isJHolomorphicOn_comp_of_differentiableAt (Jtilde H J) (ball 0 1 ∩ ball 1 r) _ u hhol
      (fun z hz => hAC.2.2 (u z) (hu₀ z (hballD hz))) Φ
      (fun σ hσ => ⟨(hΦd σ hσ.1.le hσ.2.1.le).differentiableAt,
        hΦB σ hσ.1 hσ.2.1 hσ.2.2⟩)
  have hbd : ∀ σ : ℂ, (Complex.exp σ).im = 0 → 0 ≤ σ.im → σ.im ≤ π → σ.re < s₀ →
      v σ ∈ e '' K := by
    intro σ him h0 h1 hs
    have hyim : 0 ≤ (Complex.exp σ).im := by rw [him]
    refine hb _ ⟨?_, hΦball σ h0 h1 hs⟩ (hmne _ hyim (Complex.exp_ne_zero σ))
    rw [mem_sphere_zero_iff_norm, hmn, div_eq_one_iff_eq (hnI _ hyim).ne']
    have h := hnsq (Complex.exp σ)
    rw [him, mul_zero, sub_eq_zero] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h.symm
  have hvb : ∀ x : ℝ, x < s₀ → v x ∈ e '' K ∧ v (x + π * Complex.I) ∈ e '' K := by
    intro x hx
    constructor
    · exact hbd (x : ℂ) (by rw [hexpim]; simp) (by simp) (by simp [Real.pi_pos.le])
        (by simpa using hx)
    · exact hbd ((x : ℂ) + π * Complex.I) (by rw [hexpim]; simp [Real.sin_pi])
        (by simp [Real.pi_pos.le]) (by simp) (by simpa using hx)
  have hvE : dlambdaEnergy H {z | 0 < z.im ∧ z.im < π ∧ z.re < s₀} v < ⊤ := by
    set W : Set ℂ := {z | 0 < z.im ∧ z.im < π ∧ z.re < s₀} with hW
    have hWo : IsOpen W := by
      have h1 : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
      have h2 : IsOpen {z : ℂ | z.im < π} := isOpen_lt Complex.continuous_im continuous_const
      have h3 : IsOpen {z : ℂ | z.re < s₀} := isOpen_lt Complex.continuous_re continuous_const
      exact h1.inter (h2.inter h3)
    have hinj : Set.InjOn Φ W := by
      intro σ₁ h₁ σ₂ h₂ h
      exact hexpinj ⟨h₁.1, h₁.2.1⟩ ⟨h₂.1, h₂.2.1⟩
        (hminj (hexpp σ₁ h₁.1 h₁.2.1) (hexpp σ₂ h₂.1 h₂.2.1) h)
    have h := (energy_comp_of_injOn H u Φ W hWo.measurableSet
      (fun σ hσ => (hΦd σ hσ.1.le hσ.2.1.le).differentiableAt) hinj
      (fun σ hσ => hdA _ (hΦB σ hσ.1 hσ.2.1 hσ.2.2))
      (fun σ hσ => hdP _ (hΦB σ hσ.1 hσ.2.1 hσ.2.2))).2
    rw [h]
    have hsub : Φ '' W ⊆ ball 0 1 ∩ ball 1 r := by
      rintro _ ⟨σ, hσ, rfl⟩; exact hΦB σ hσ.1 hσ.2.1 hσ.2.2
    have hle1 : dlambdaEnergy H (Φ '' W) u ≤ dlambdaEnergy H (ball 0 1 ∩ ball 1 r) u :=
      lintegral_mono_set hsub
    have hadm : Admissible (fun _ : ℝ => (1 : ℝ)) :=
      ⟨contDiff_const, monotone_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
    have hle2 : dlambdaEnergy H (ball 0 1 ∩ ball 1 r) u ≤ energy H (ball 0 1 ∩ ball 1 r) u := by
      refine le_iSup₂_of_le (fun _ : ℝ => (1 : ℝ)) hadm (le_of_eq ?_)
      show ∫⁻ z in ball 0 1 ∩ ball 1 r, ENNReal.ofReal (dlambdaDensity H u z) = _
      congr 1
      funext z
      simp [energyDensity, dlambdaDensity]
    exact lt_of_le_of_lt (hle1.trans hle2) hE
  have hvgrad : ∀ z : ℂ, 0 < z.im → z.im < π → z.re < s₀ → gradNorm H v z ≤ 2 * |C| := by
    intro σ h0 h1 hs
    have hw := hsmall σ hs
    have hwh : ‖Complex.exp σ‖ ≤ 1 / 2 := hw.le.trans (min_le_right _ _)
    obtain ⟨hI1, -⟩ := hIw _ hwh
    have hg := gradNorm_comp_of_differentiableAt H u Φ σ
      (hΦd σ h0.le h1.le).differentiableAt (hdA _ (hΦB σ h0 h1 hs)) (hdP _ (hΦB σ h0 h1 hs))
    have hk := hkey σ h0.le h1.le
    have hΦr : ‖Φ σ - 1‖ < rG := (hΦr' σ h0.le h1.le hs).trans_le (min_le_right _ _)
    have hCb := hC _ (hΦB σ h0 h1 hs).1 hΦr
    have hgv : gradNorm H v σ = ‖deriv Φ σ‖ * gradNorm H u (Φ σ) := hg
    have hgn : 0 ≤ gradNorm H u (Φ σ) := add_nonneg (norm_nonneg _) (norm_nonneg _)
    -- gradNorm v * ‖I + e^σ‖ = ‖Φ σ - 1‖ * gradNorm u ≤ |C|
    have h3 : gradNorm H v σ * ‖Complex.I + Complex.exp σ‖ ≤ |C| := by
      rw [hgv, mul_right_comm, hk]; exact hCb.trans (le_abs_self C)
    have hgv0 : 0 ≤ gradNorm H v σ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hI1 hgv0]
  have hDS := eventually_norm_fderiv_lt_halfStrip H hH J hJ e ρ he K hK hKρ hK₀ v s₀ hvs hv0
    hvhol hvb hvE (2 * |C|) hvgrad
  -- conclusion
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨s₁, hs₁⟩ := hDS (ε / 2) (by linarith)
  set δ : ℝ := Real.exp (min s₀ s₁) with hδ
  have hδpos : 0 < δ := Real.exp_pos _
  have hδ1 : δ ≤ δ₀ := by
    rw [hδ, ← Real.exp_log hδ₀pos]; exact Real.exp_le_exp.2 (min_le_left _ _)
  refine ⟨min δ 1, lt_min hδpos one_pos, fun z hz hzd => ?_⟩
  rw [dist_eq_norm] at hzd
  have hzr : ‖z - 1‖ < δ := hzd.trans_le (min_le_left _ _)
  have hr1 : ‖z - 1‖ < 1 := hzd.trans_le (min_le_right _ _)
  have h1z : (1 : ℂ) + z ≠ 0 := fun h => by
    have : z = -1 := by linear_combination h
    rw [this] at hr1; norm_num at hr1
  set w : ℂ := Complex.I * (1 - z) / (1 + z) with hwdef
  have hIw' : Complex.I + w = 2 * Complex.I / (1 + z) := by
    rw [hwdef]; field_simp; ring
  have hmw : m w = z := by
    have hIw0 : Complex.I + w ≠ 0 := by
      rw [hIw']; exact div_ne_zero (by simp) h1z
    simp only [hm]
    rw [div_eq_iff hIw0, hIw', hwdef]
    field_simp
    ring
  have hwim : 0 < w.im := by
    have h := hnsq w
    by_contra hc
    push_neg at hc
    have hle : ‖Complex.I + w‖ ≤ ‖Complex.I - w‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
    have hIw0 : 0 < ‖Complex.I + w‖ := by
      rw [hIw', norm_div]; exact div_pos (by simp) (norm_pos_iff.2 h1z)
    have : ‖m w‖ ≥ 1 := by
      simp only [hm, norm_div]; rw [ge_iff_le, le_div_iff₀ hIw0, one_mul]; exact hle
    rw [hmw] at this
    have := mem_ball_zero_iff.1 hz
    linarith
  have h1zn : 1 ≤ ‖1 + z‖ := by
    have h := norm_sub_norm_le (2 : ℂ) (1 - z)
    have e2 : (2 : ℂ) - (1 - z) = 1 + z := by ring
    rw [e2] at h
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [norm_sub_rev] at hr1
    linarith
  have hwn : ‖w‖ ≤ ‖z - 1‖ := by
    rw [hwdef, norm_div, norm_mul, Complex.norm_I, one_mul, norm_sub_rev]
    exact div_le_self (norm_nonneg _) h1zn
  have hw0 : w ≠ 0 := fun h => by rw [h] at hwim; simp at hwim
  set σ : ℂ := Complex.log w with hσ
  have hexpσ : Complex.exp σ = w := Complex.exp_log hw0
  have hσ0 : 0 < σ.im := by
    rw [hσ, Complex.log_im]
    rcases (Complex.arg_nonneg_iff.2 hwim.le).lt_or_eq with h | h
    · exact h
    · exfalso
      have := (Complex.arg_eq_zero_iff.1 h.symm).2
      linarith
  have hσπ : σ.im < π := by
    rw [hσ, Complex.log_im]
    exact Complex.arg_lt_pi_iff.2 (Or.inr hwim.ne')
  have hσre : σ.re < min s₀ s₁ := by
    rw [hσ, Complex.log_re]
    have : ‖w‖ < δ := hwn.trans_lt hzr
    rw [← Real.log_exp (min s₀ s₁)]
    exact Real.log_lt_log (norm_pos_iff.2 hw0) this
  have hΦσ : Φ σ = z := by simp only [hΦ, hexpσ, hmw]
  have hlt := hs₁ σ hσ0 hσπ (hσre.trans_le (min_le_right _ _))
  have hnc := norm_fderiv_comp_of_differentiableAt u Φ σ
    (hΦd σ hσ0.le hσπ.le).differentiableAt (by
      rw [hΦσ]
      refine hdU z ⟨hz, ?_⟩
      rw [mem_ball, dist_eq_norm]
      have : δ₀ ≤ r / 8 := (min_le_left _ _).trans (by
        have := min_le_left r rG; linarith)
      linarith [hzr, hδ1])
  have hk := hkey σ hσ0.le hσπ.le
  rw [hΦσ, hexpσ] at hk
  rw [hΦσ] at hnc
  have hwh : ‖w‖ ≤ 1 / 2 := (hwn.trans hzr.le).trans (hδ1.trans (min_le_right _ _))
  obtain ⟨-, hI2⟩ := hIw w hwh
  have hfn : ‖fderiv ℝ v σ‖ = ‖deriv Φ σ‖ * ‖fderiv ℝ u z‖ := hnc
  have hgoal : ‖z - 1‖ * ‖fderiv ℝ u z‖ = ‖Complex.I + w‖ * ‖fderiv ℝ v σ‖ := by
    rw [hfn, ← hk]; ring
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    hgoal]
  calc ‖Complex.I + w‖ * ‖fderiv ℝ v σ‖ ≤ 2 * ‖fderiv ℝ v σ‖ :=
        mul_le_mul_of_nonneg_right hI2 (norm_nonneg _)
    _ < 2 * (ε / 2) := by linarith
    _ = ε := by ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (r : ℝ) (hr : 0 < r) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u ((closedBall 0 1 ∩ ball 1 r) \ {1}))
    (hu₀ : ∀ z ∈ (closedBall 0 1 ∩ ball 1 r) \ {1}, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1 ∩ ball 1 r) u)
    (hE : energy H (ball 0 1 ∩ ball 1 r) u < ⊤)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1 ∩ ball 1 r, z ≠ 1 → u z ∈ e '' K)
    (hG : ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖z - 1‖ < s →
      ‖z - 1‖ * gradNorm H u z ≤ C) :
    Tendsto (fun z => ‖z - 1‖ * ‖fderiv ℝ u z‖) (𝓝[ball 0 1] 1) (𝓝 0) :=
  tendsto_norm_sub_one_mul_fderiv_local_boundary_puncture_aux H hH J hJ e ρ he K hK hKρ hK₀ r hr u hu hu₀ hhol hE hb hG
