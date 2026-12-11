-- Prove2me | solution 1 for FiniteEnergyPlane.exists_disk_of_halfPlane
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T09:50:34.618761+00:00
-- url     : https://prove2.me/submissions/582d17a5-72a1-4a9e-9499-23ef7b9b2327

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib
import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Theorems.hex_35.hex_0f.Thm_FiniteEnergyPlane_exists_extension_boundary_puncture
import Theorems.hex_68.hex_ac.Thm_FiniteEnergyPlane_energy_comp_of_injOn
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_29.hex_32.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_of_differentiableAt



/-! Plumbing for P fb9b3dbb: the Möbius map `m w = (i - w)/(i + w)` on the real line. -/

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped Real

theorem gbpm_exp_arctan (x : ℝ) :
    Complex.exp (((2 * Real.arctan x : ℝ) : ℂ) * Complex.I) * (1 - Complex.I * x) =
      1 + Complex.I * x := by
  set a := Real.arctan x with ha
  have hc : 0 < Real.cos a := Real.cos_arctan_pos x
  have hx : x = Real.sin a / Real.cos a := by rw [← Real.tan_eq_sin_div_cos, ha, Real.tan_arctan]
  have hs := Real.sin_sq_add_cos_sq a
  have hC : Real.cos (2 * a) + Real.sin (2 * a) * x = 1 := by
    rw [Real.cos_two_mul, Real.sin_two_mul, hx]; field_simp; nlinarith [hs]
  have hS : Real.sin (2 * a) - Real.cos (2 * a) * x = x := by
    rw [Real.cos_two_mul, Real.sin_two_mul, hx]; field_simp; nlinarith [hs]
  have he : Complex.exp (((2 * a : ℝ) : ℂ) * Complex.I) =
      (Real.cos (2 * a) : ℂ) + (Real.sin (2 * a) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [he]
  apply Complex.ext
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; linarith
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; linarith

theorem gbpm_m_real (x : ℝ) :
    (Complex.I - x) / (Complex.I + x) = ccwLoop 1 (Real.arctan x / π) := by
  have hden : Complex.I + x ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this
  have h1 : (1 : ℂ) - Complex.I * x ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this
  have e := gbpm_exp_arctan x
  have hl : ccwLoop 1 (Real.arctan x / π) =
      Complex.exp (((2 * Real.arctan x : ℝ) : ℂ) * Complex.I) := by
    simp only [ccwLoop, Complex.ofReal_one, one_mul]
    congr 2; push_cast; field_simp
  rw [hl, div_eq_iff hden]
  have e2 : Complex.exp (((2 * Real.arctan x : ℝ) : ℂ) * Complex.I) =
      (1 + Complex.I * x) / (1 - Complex.I * x) := by rw [eq_div_iff h1]; exact e
  rw [e2]; field_simp
  ring_nf; rw [Complex.I_sq]; ring

theorem gbpm_ccw_half (x : ℝ) :
    ccwLoop 1 (1 / 2 + Real.arctan x / π) = -((Complex.I - x) / (Complex.I + x)) := by
  rw [gbpm_m_real]
  simp only [ccwLoop, Complex.ofReal_one, one_mul]
  rw [show -Complex.exp (((2 * π * (Real.arctan x / π) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (π * Complex.I) * Complex.exp (((2 * π * (Real.arctan x / π) : ℝ) : ℂ) * Complex.I)
      by rw [Complex.exp_pi_mul_I]; ring, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem gbpm_n_ccw (x : ℝ) :
    Complex.I * (1 + ccwLoop 1 (1 / 2 + Real.arctan x / π)) /
      (1 - ccwLoop 1 (1 / 2 + Real.arctan x / π)) = x := by
  have hden : Complex.I + x ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this
  rw [gbpm_ccw_half]
  have h2 : (1 : ℂ) - -((Complex.I - x) / (Complex.I + x)) = 2 * Complex.I / (Complex.I + x) := by
    field_simp; ring
  rw [h2]
  field_simp
  ring

end FiniteEnergyPlane

/-! Child W of P fb9b3dbb: a finite-energy half-plane with boundary on `e(K)` closes up to a disk. -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem gbpw_n_im (z : ℂ) :
    (Complex.I * (1 + z) / (1 - z)).im = (1 - Complex.normSq z) / Complex.normSq (1 - z) := by
  rw [Complex.div_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.normSq_apply]
  ring

theorem gbpw_n_psi (w : ℂ) (hw : Complex.I + w ≠ 0) :
    Complex.I * (1 + -((Complex.I - w) / (Complex.I + w))) /
      (1 - -((Complex.I - w) / (Complex.I + w))) = w := by
  have h1 : (1 : ℂ) + -((Complex.I - w) / (Complex.I + w)) = 2 * w / (Complex.I + w) := by
    field_simp; ring
  have h2 : (1 : ℂ) - -((Complex.I - w) / (Complex.I + w)) = 2 * Complex.I / (Complex.I + w) := by
    field_simp; ring
  rw [h1, h2]
  field_simp

theorem gbpw_normSq_diff (w : ℂ) :
    ‖Complex.I + w‖ ^ 2 - ‖Complex.I - w‖ ^ 2 = 4 * w.im := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
    Complex.I_im]
  ring

theorem exists_disk_of_halfPlane_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (w : ℂ → V 1) (hw : ContDiffOn ℝ ∞ w {z | 0 ≤ z.im}) (hw0 : ∀ z : ℂ, 0 ≤ z.im → w z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} w)
    (hE : energy H {z | 0 < z.im} w < ⊤) (hb : ∀ x : ℝ, w x ∈ e '' K)
    (hnc : ∃ z₁ z₂ : ℂ, 0 < z₁.im ∧ 0 < z₂.im ∧ w z₁ ≠ w z₂) :
    ∃ v : ℂ → V 1, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, v z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) v ∧
      (∀ z ∈ sphere (0 : ℂ) 1, v z ∈ e '' K) ∧
      (∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, v z₁ ≠ v z₂) ∧
      ∀ x : ℝ, w x = v (ccwLoop 1 (1 / 2 + Real.arctan x / π)) := by
  classical
  obtain ⟨hAC, hprojs, haCs, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  set Hc : Set ℂ := {z : ℂ | 0 ≤ z.im} with hHc
  set Hp : Set ℂ := {z : ℂ | 0 < z.im} with hHp
  have hHpo : IsOpen Hp := isOpen_lt continuous_const Complex.continuous_im
  have hHpc : ∀ z ∈ Hp, Hc ∈ 𝓝 z := fun z hz =>
    Filter.mem_of_superset (hHpo.mem_nhds hz) fun x (hx : 0 < x.im) => (le_of_lt hx : 0 ≤ x.im)
  -- the map `n` from the disk to the half-plane
  set n : ℂ → ℂ := fun z => Complex.I * (1 + z) / (1 - z) with hn
  set D1 : Set ℂ := closedBall (0 : ℂ) 1 \ {1} with hD1
  have h1z : ∀ z : ℂ, z ≠ 1 → (1 : ℂ) - z ≠ 0 := fun z hz h => hz (by linear_combination -h)
  have hnsq : ∀ z : ℂ, z ≠ 1 → 0 < Complex.normSq (1 - z) := fun z hz =>
    Complex.normSq_pos.2 (h1z z hz)
  have hnormSq : ∀ z : ℂ, Complex.normSq z = ‖z‖ ^ 2 := fun z => (Complex.sq_norm z).symm
  have hnHc : ∀ z ∈ D1, n z ∈ Hc := by
    intro z hz
    show 0 ≤ (n z).im
    simp only [hn]
    rw [gbpw_n_im]
    refine div_nonneg ?_ (hnsq z hz.2).le
    rw [hnormSq]
    have := mem_closedBall_zero_iff.1 hz.1
    nlinarith [norm_nonneg z]
  have hnHp : ∀ z ∈ ball (0 : ℂ) 1, n z ∈ Hp := by
    intro z hz
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
    show 0 < (n z).im
    simp only [hn]
    rw [gbpw_n_im]
    refine div_pos ?_ (hnsq z hz1)
    rw [hnormSq]
    have := mem_ball_zero_iff.1 hz
    nlinarith [norm_nonneg z]
  have hballD : ball (0 : ℂ) 1 ⊆ D1 := fun z hz =>
    ⟨ball_subset_closedBall hz, fun h => by
      rw [Set.mem_singleton_iff] at h; rw [h] at hz; simp at hz⟩
  have hnd : ∀ z : ℂ, z ≠ 1 → DifferentiableAt ℂ n z := fun z hz =>
    ((differentiableAt_const _).mul ((differentiableAt_const _).add differentiableAt_id)).div
      ((differentiableAt_const _).sub differentiableAt_id) (h1z z hz)
  have hncd : ContDiffOn ℝ ∞ n D1 := by
    have h : ContDiffOn ℂ ∞ n D1 :=
      (contDiffOn_const.mul (contDiffOn_const.add contDiffOn_id)).div
        (contDiffOn_const.sub contDiffOn_id) fun z hz => h1z z hz.2
    exact h.restrict_scalars ℝ
  -- the transferred map
  set ut : ℂ → V 1 := fun z => w (n z) with hut
  have huts : ContDiffOn ℝ ∞ ut D1 := hw.comp hncd hnHc
  have hut0 : ∀ z ∈ D1, ut z ≠ 0 := fun z hz => hw0 _ (hnHc z hz)
  have huthol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) ut :=
    isJHolomorphicOn_comp_of_differentiableAt (Jtilde H J) Hp (ball 0 1) w hhol
      (fun z hz => hAC.2.2 (w z) (hw0 z (le_of_lt hz))) n
      (fun z hz => ⟨hnd z (hballD hz).2, hnHp z hz⟩)
  have hdA : ∀ z ∈ Hp, DifferentiableAt ℝ (fun y => aCoord H (w y)) z := by
    intro z hz
    have h := (haCs.comp hw fun y hy => hw0 y hy).differentiableOn (by simp)
    exact (h z (le_of_lt (show (0 : ℝ) < z.im from hz))).differentiableAt (hHpc z hz)
  have hdP : ∀ z ∈ Hp, DifferentiableAt ℝ (fun y => proj H (w y)) z := by
    intro z hz
    have h := (hprojs.comp hw fun y hy => hw0 y hy).differentiableOn (by simp)
    exact (h z (le_of_lt (show (0 : ℝ) < z.im from hz))).differentiableAt (hHpc z hz)
  have hninj : Set.InjOn n (ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ h
    have h1 := h1z z₁ (hballD hz₁).2
    have h2 := h1z z₂ (hballD hz₂).2
    simp only [hn] at h
    rw [div_eq_div_iff h1 h2] at h
    have : (2 * Complex.I) * (z₁ - z₂) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h3 | h3
    · simp at h3
    · exact sub_eq_zero.1 h3
  have hutE : energy H (ball 0 1) ut < ⊤ := by
    have h := (energy_comp_of_injOn H w n (ball 0 1) measurableSet_ball
      (fun z hz => hnd z (hballD hz).2) hninj
      (fun z hz => hdA _ (hnHp z hz)) (fun z hz => hdP _ (hnHp z hz))).1
    rw [h]
    refine lt_of_le_of_lt (iSup₂_mono fun _ _ => lintegral_mono_set ?_) hE
    rintro _ ⟨z, hz, rfl⟩
    exact hnHp z hz
  have hutb : ∀ z ∈ sphere (0 : ℂ) 1, z ≠ 1 → ut z ∈ e '' K := by
    intro z hz hz1
    have him : (n z).im = 0 := by
      simp only [hn]
      rw [gbpw_n_im, hnormSq, mem_sphere_zero_iff_norm.1 hz]
      simp
    have : n z = ((n z).re : ℂ) := Complex.ext (by simp) (by simp [him])
    simp only [hut]
    rw [this]
    exact hb _
  -- the extension over the puncture
  obtain ⟨v, hvs, hvu⟩ := exists_extension_boundary_puncture H hH J hJ e ρ he K hK hKρ hK₀ ut
    huts hut0 huthol hutE hutb
  -- the inverse map `ψ`
  set ψ : ℂ → ℂ := fun w => -((Complex.I - w) / (Complex.I + w)) with hψ
  have hden : ∀ w : ℂ, 0 ≤ w.im → Complex.I + w ≠ 0 := fun w hw h => by
    have := congrArg Complex.im h
    simp at this; linarith
  have hnψ : ∀ w : ℂ, 0 ≤ w.im → n (ψ w) = w := fun w hw => gbpw_n_psi w (hden w hw)
  have hψn : ∀ w : ℂ, 0 ≤ w.im → ‖ψ w‖ = ‖Complex.I - w‖ / ‖Complex.I + w‖ := fun w _ => by
    simp only [hψ, norm_neg, norm_div]
  have hψ1 : ∀ w : ℂ, 0 ≤ w.im → ψ w ≠ 1 := by
    intro w hw h
    simp only [hψ] at h
    rw [neg_eq_iff_eq_neg, div_eq_iff (hden w hw)] at h
    have : (2 : ℂ) * Complex.I = 0 := by linear_combination h
    simp at this
  have hψball : ∀ w : ℂ, 0 < w.im → ψ w ∈ ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_iff, hψn w hw.le, div_lt_one (norm_pos_iff.2 (hden w hw.le))]
    have h := gbpw_normSq_diff w
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
  have hψsph : ∀ x : ℝ, ψ x ∈ sphere (0 : ℂ) 1 := by
    intro x
    have hx : (0 : ℝ) ≤ (x : ℂ).im := by simp
    rw [mem_sphere_zero_iff_norm, hψn _ hx, div_eq_one_iff_eq (norm_pos_iff.2 (hden _ hx)).ne']
    have h := gbpw_normSq_diff (x : ℂ)
    simp only [Complex.ofReal_im, mul_zero, sub_eq_zero] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h.symm
  have hvψ : ∀ x : ℝ, v (ψ x) = w x := by
    intro x
    have hx : (0 : ℝ) ≤ (x : ℂ).im := by simp
    rw [hvu _ (sphere_subset_closedBall (hψsph x)) (hψ1 _ hx)]
    simp only [hut]
    rw [hnψ _ hx]
  -- `ψ x → 1` as `x → ∞`
  have hψlim : Tendsto (fun x : ℝ => ψ x) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hval : ∀ x : ℝ, 1 ≤ x → ‖ψ x - 1‖ ≤ 2 / x := by
      intro x hx
      have hx0 : (0 : ℝ) ≤ (x : ℂ).im := by simp
      have hd := hden (x : ℂ) hx0
      have e1 : ψ x - 1 = -2 * Complex.I / (Complex.I + x) := by
        simp only [hψ]; field_simp; ring
      rw [e1, norm_div, norm_mul, norm_neg, Complex.norm_I, mul_one]
      have h2 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [h2, div_le_div_iff₀ (norm_pos_iff.2 hd) (by linarith)]
      have : x ≤ ‖Complex.I + x‖ := by
        have := Complex.abs_re_le_norm (Complex.I + x)
        simp at this
        linarith [le_abs_self x]
      nlinarith
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.eventually_atTop.2 ⟨1, hval⟩) ?_
    exact (tendsto_const_nhds.div_atTop tendsto_id)
  -- `v 1 ∈ e(K)`
  have hcl : IsClosed (e '' K) := (hK.image he.1.continuous).isClosed
  have hv1 : v 1 ∈ e '' K := by
    have hct : ContinuousWithinAt v (closedBall 0 1) 1 :=
      hvs.continuousOn.continuousWithinAt (by simp)
    have hlim : Tendsto (fun x : ℝ => v (ψ x)) atTop (𝓝 (v 1)) :=
      hct.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hψlim, Eventually.of_forall fun x =>
        sphere_subset_closedBall (hψsph x)⟩)
    refine hcl.mem_of_tendsto hlim (Eventually.of_forall fun x => ?_)
    rw [hvψ]; exact hb x
  have hvb : ∀ z ∈ sphere (0 : ℂ) 1, v z ∈ e '' K := by
    intro z hz
    by_cases h1 : z = 1
    · rw [h1]; exact hv1
    · rw [hvu z (sphere_subset_closedBall hz) h1]; exact hutb z hz h1
  have hS0 : ∀ y ∈ e '' K, y ≠ 0 := by
    rintro _ ⟨y, hy, rfl⟩ h0
    have hH1 : H (e y) = 1 := he.2.2.1 (hKρ hy)
    rw [h0] at hH1
    have := hH.2.2 0 hH1
    simp at this
  have hv0 : ∀ z ∈ closedBall (0 : ℂ) 1, v z ≠ 0 := by
    intro z hz
    by_cases h1 : z = 1
    · rw [h1]; exact hS0 _ hv1
    · rw [hvu z hz h1]; exact hut0 z ⟨hz, h1⟩
  -- holomorphy
  have hvhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) v := by
    intro z hz
    have heq : v =ᶠ[𝓝 z] ut := Filter.mem_of_superset (isOpen_ball.mem_nhds hz)
      fun y hy => hvu y (ball_subset_closedBall hy) (hballD hy).2
    obtain ⟨hd, hdb⟩ := huthol z hz
    refine ⟨heq.differentiableAt_iff.2 hd, ?_⟩
    unfold JHolomorphic.dbarJ at hdb ⊢
    rw [heq.fderiv_eq, heq.eq_of_nhds]
    exact hdb
  refine ⟨v, hvs, hv0, hvhol, hvb, ?_, ?_⟩
  · obtain ⟨z₁, z₂, h1, h2, hne⟩ := hnc
    refine ⟨ψ z₁, hψball z₁ h1, ψ z₂, hψball z₂ h2, ?_⟩
    rw [hvu _ (ball_subset_closedBall (hψball z₁ h1)) (hψ1 _ h1.le),
      hvu _ (ball_subset_closedBall (hψball z₂ h2)) (hψ1 _ h2.le)]
    simp only [hut]
    rw [hnψ _ h1.le, hnψ _ h2.le]
    exact hne
  · intro x
    rw [gbpm_ccw_half]
    exact (hvψ x).symm

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ)
    (K : Set ℂ) (hK : IsCompact K) (hKρ : K ⊆ ball 0 ρ) (hK₀ : ∀ z ∈ K, charField e z ≠ 0)
    (w : ℂ → V 1) (hw : ContDiffOn ℝ ∞ w {z | 0 ≤ z.im}) (hw0 : ∀ z : ℂ, 0 ≤ z.im → w z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} w)
    (hE : energy H {z | 0 < z.im} w < ⊤) (hb : ∀ x : ℝ, w x ∈ e '' K)
    (hnc : ∃ z₁ z₂ : ℂ, 0 < z₁.im ∧ 0 < z₂.im ∧ w z₁ ≠ w z₂) :
    ∃ v : ℂ → V 1, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, v z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) v ∧
      (∀ z ∈ sphere (0 : ℂ) 1, v z ∈ e '' K) ∧
      (∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, v z₁ ≠ v z₂) ∧
      ∀ x : ℝ, w x = v (ccwLoop 1 (1 / 2 + Real.arctan x / π)) :=
  exists_disk_of_halfPlane_aux H hH J hJ e ρ he K hK hKρ hK₀ w hw hw0 hhol hE hb hnc
