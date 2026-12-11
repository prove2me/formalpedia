-- Prove2me | solution 1 for FiniteEnergyPlane.exists_reebOrbit_frequently_dlambdaEnergy_ball_gt
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T09:46:59.155238+00:00
-- url     : https://prove2.me/submissions/ded34735-781a-4e07-b721-61fe83d91265

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Theorems.hex_5d.hex_13.Thm_FiniteEnergyPlane_exists_bubble
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_68.hex_ac.Thm_FiniteEnergyPlane_energy_comp_of_injOn
import Theorems.hex_19.hex_a4.Thm_FiniteEnergyPlane_gradNorm_comp_of_differentiableAt
import Theorems.hex_29.hex_32.Thm_FiniteEnergyPlane_isJHolomorphicOn_comp_of_differentiableAt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations



/-! Child S1 of S (leaf Q 49367b17): gradient blow-up on balls keeps the energy of a periodic orbit. -/

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem gbqS1_energy_mono {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) {A B : Set ℂ} (h : A ⊆ B) :
    energy H A u ≤ energy H B u :=
  iSup₂_mono fun _ _ => lintegral_mono_set h

theorem gbqS1_dlambda_mono {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) {A B : Set ℂ} (h : A ⊆ B) :
    dlambdaEnergy H A u ≤ dlambdaEnergy H B u :=
  lintegral_mono_set h

theorem exists_reebOrbit_frequently_dlambdaEnergy_ball_gt_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (u : ℕ → ℂ → V n) (ζ : ℕ → ℂ) (s : ℕ → ℝ) (hs : ∀ k, 0 < s k) (hs1 : ∀ k, s k ≤ 1)
    (hu : ∀ k, IsFiniteEnergyCurve H J (ball (ζ k) (s k)) (u k)) (C : ℝ)
    (hC : ∀ k, energy H (ball (ζ k) (s k)) (u k) ≤ ENNReal.ofReal C)
    (p : ℕ → ℂ) (hp : ∀ k, p k ∈ ball (ζ k) (s k))
    (hblow : Tendsto (fun k => s k * gradNorm H (u k) (p k)) atTop atTop)
    (hB : ∃ B : ℝ, ∀ k, ‖p k - ζ k‖ * gradNorm H (u k) (p k) ≤ B) :
    ∃ Q : ReebOrbit H, Q.T ≤ C ∧ ∀ η > 0, ∀ δ > 0, ∃ᶠ k in atTop,
      ENNReal.ofReal (Q.T - η) < dlambdaEnergy H (ball (ζ k) (s k) ∩ ball (ζ k) δ) (u k) := by
  classical
  obtain ⟨B, hB⟩ := hB
  have hB0 : 0 ≤ B := le_trans (mul_nonneg (norm_nonneg _) (by
    unfold gradNorm; positivity)) (hB 0)
  obtain ⟨hAC, hprojs, haCs, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hopen0 : IsOpen {y : V n | y ≠ 0} := isClosed_singleton.isOpen_compl
  -- differentiability of `a ∘ u` and `pr ∘ u` inside the balls
  have hdiff : ∀ k, ∀ y ∈ ball (ζ k) (s k),
      DifferentiableAt ℝ (fun y => aCoord H (u k y)) y ∧
        DifferentiableAt ℝ (fun y => proj H (u k y)) y := by
    intro k y hy
    have hud : DifferentiableAt ℝ (u k) y :=
      ((hu k).1.differentiableOn (by simp) y hy).differentiableAt (isOpen_ball.mem_nhds hy)
    have hne : u k y ≠ 0 := (hu k).2.1 y hy
    have ha : DifferentiableAt ℝ (aCoord H) (u k y) :=
      (haCs.differentiableOn (by simp) _ hne).differentiableAt (hopen0.mem_nhds hne)
    have hpr : DifferentiableAt ℝ (proj H) (u k y) :=
      (hprojs.differentiableOn (by simp) _ hne).differentiableAt (hopen0.mem_nhds hne)
    exact ⟨ha.comp y hud, hpr.comp y hud⟩
  -- a subsequence along which `s * |∇u(p)| ≥ (k + 1)²`
  have hev : ∀ m : ℕ, ∀ᶠ k in atTop, ((m : ℝ) + 1) ^ 2 ≤ s k * gradNorm H (u k) (p k) :=
    fun m => hblow.eventually_ge_atTop _
  obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_eventually hev
  set a : ℕ → ℝ := fun k => s (φ k) / ((k : ℝ) + 1) with hadef
  have hapos : ∀ k, 0 < a k := fun k => div_pos (hs _) (by positivity)
  set A : ℕ → ℂ → ℂ := fun k w => ζ (φ k) + (a k : ℂ) * w with hAdef
  have hAd : ∀ k w, DifferentiableAt ℂ (A k) w := fun k w => by simp only [hAdef]; fun_prop
  have hAcd : ∀ k, ContDiff ℝ ∞ (A k) := fun k => by
    have h1 : ContDiff ℝ ∞ (fun _ : ℂ => ζ (φ k)) := contDiff_const
    have h2 : ContDiff ℝ ∞ (fun x : ℂ => (a k : ℂ) * x) :=
      (contDiff_const (c := (a k : ℂ))).mul contDiff_id
    exact h1.add h2
  have hAnorm : ∀ k w, ‖A k w - ζ (φ k)‖ = a k * ‖w‖ := fun k w => by
    simp only [hAdef, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hapos k)]
  set U : ℕ → Set ℂ := fun k => ball (0 : ℂ) ((k : ℝ) + 1) with hUdef
  have hAU : ∀ k, ∀ w ∈ U k, A k w ∈ ball (ζ (φ k)) (s (φ k)) := by
    intro k w hw
    rw [mem_ball, dist_eq_norm, hAnorm]
    have hw' : ‖w‖ < (k : ℝ) + 1 := mem_ball_zero_iff.1 hw
    calc a k * ‖w‖ < a k * ((k : ℝ) + 1) := mul_lt_mul_of_pos_left hw' (hapos k)
      _ = s (φ k) := by simp only [hadef]; field_simp
  have hAinj : ∀ k, InjOn (A k) univ := fun k x _ y _ h => by
    simp only [hAdef, add_right_inj] at h
    exact mul_left_cancel₀ (by exact_mod_cast (hapos k).ne') h
  -- the rescaled curves
  set v : ℕ → ℂ → V n := fun k w => u (φ k) (A k w) with hvdef
  have hvE : ∀ k (W : Set ℂ), MeasurableSet W → W ⊆ U k →
      energy H W (v k) = energy H (A k '' W) (u (φ k)) ∧
        dlambdaEnergy H W (v k) = dlambdaEnergy H (A k '' W) (u (φ k)) := by
    intro k W hW hWU
    exact energy_comp_of_injOn H (u (φ k)) (A k) W hW (fun z _ => hAd k z)
      ((hAinj k).mono (subset_univ _)) (fun z hz => (hdiff _ _ (hAU k z (hWU hz))).1)
      (fun z hz => (hdiff _ _ (hAU k z (hWU hz))).2)
  have hvC : ∀ k, energy H (U k) (v k) ≤ ENNReal.ofReal C := by
    intro k
    rw [(hvE k (U k) measurableSet_ball subset_rfl).1]
    refine (gbqS1_energy_mono H _ ?_).trans (hC _)
    rintro _ ⟨w, hw, rfl⟩; exact hAU k w hw
  have hv : ∀ k, IsFiniteEnergyCurve H J (U k) (v k) := by
    intro k
    obtain ⟨hsm, hne, hhol, hE⟩ := hu (φ k)
    refine ⟨hsm.comp (hAcd k).contDiffOn
      (fun w hw => hAU k w hw), fun w hw => hne _ (hAU k w hw), ?_,
      lt_of_le_of_lt (hvC k) ENNReal.ofReal_lt_top⟩
    exact isJHolomorphicOn_comp_of_differentiableAt (Jtilde H J) (ball (ζ (φ k)) (s (φ k)))
      (U k) (u (φ k)) hhol (fun z hz => hAC.2.2 (u (φ k) z) (hne z hz)) (A k)
      (fun w hw => ⟨hAd k w, hAU k w hw⟩)
  -- the blow-up points
  set w : ℕ → ℂ := fun k => (p (φ k) - ζ (φ k)) / (a k : ℂ) with hwdef
  have hAw : ∀ k, A k (w k) = p (φ k) := fun k => by
    have : (a k : ℂ) ≠ 0 := by exact_mod_cast (hapos k).ne'
    simp only [hAdef, hwdef]; field_simp; ring
  have hwn : ∀ k, ‖w k‖ = ‖p (φ k) - ζ (φ k)‖ / a k := fun k => by
    simp only [hwdef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hapos k)]
  have hsg : ∀ k : ℕ, ((k : ℝ) + 1) ^ 2 ≤ s (φ k) * gradNorm H (u (φ k)) (p (φ k)) := hφP
  have hgpos : ∀ k, 0 < gradNorm H (u (φ k)) (p (φ k)) := by
    intro k
    have h := hsg k
    have h1 : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 := by positivity
    by_contra hg; push_neg at hg
    have : s (φ k) * gradNorm H (u (φ k)) (p (φ k)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hs _).le hg
    linarith
  have hwU : ∀ k, w k ∈ U k := by
    intro k
    rw [mem_ball_zero_iff, hwn, div_lt_iff₀ (hapos k)]
    have := hp (φ k)
    rw [mem_ball, dist_eq_norm] at this
    calc ‖p (φ k) - ζ (φ k)‖ < s (φ k) := this
      _ = ((k : ℝ) + 1) * a k := by simp only [hadef]; field_simp
  have hwB : ∀ k, ‖w k‖ ≤ B := by
    intro k
    rw [hwn, div_le_iff₀ (hapos k)]
    have hg := hgpos k
    have h1 := hB (φ k)
    have h2 := hsg k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    -- `‖p - ζ‖ ≤ B / g ≤ B s / (k + 1)`
    have h3 : ‖p (φ k) - ζ (φ k)‖ ≤ B / gradNorm H (u (φ k)) (p (φ k)) := by
      rw [le_div_iff₀ hg]; exact h1
    have h4 : B / gradNorm H (u (φ k)) (p (φ k)) ≤ B * a k := by
      simp only [hadef]
      rw [div_le_iff₀ hg, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hgv : ∀ k, gradNorm H (v k) (w k) = a k * gradNorm H (u (φ k)) (p (φ k)) := by
    intro k
    have hpd := hdiff _ _ (hp (φ k))
    rw [← hAw k] at hpd
    have h := gradNorm_comp_of_differentiableAt H (u (φ k)) (A k) (w k) (hAd k (w k)) hpd.1 hpd.2
    have hder : deriv (A k) (w k) = (a k : ℂ) := by
      have : HasDerivAt (fun x => ζ (φ k) + (a k : ℂ) * x) ((a k : ℂ) * 1) (w k) :=
        ((hasDerivAt_id' (w k)).const_mul (a k : ℂ)).const_add (ζ (φ k))
      show deriv (fun x => ζ (φ k) + (a k : ℂ) * x) (w k) = _
      rw [this.deriv, mul_one]
    rw [show v k = fun z => u (φ k) (A k z) from rfl, h, hder, hAw k, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hapos k)]
  have hblow' : Tendsto (fun k => gradNorm H (v k) (w k)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) (tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ))))
    rw [hgv]
    simp only [hadef]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [hsg k]
  have hUo : ∀ k, IsOpen (U k) := fun k => isOpen_ball
  have hUm : Monotone U := fun i j hij => ball_subset_ball (by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    linarith)
  have hUsub : ∀ k, U k ⊆ (↑(∅ : Finset ℂ))ᶜ := fun k => by simp
  have hUun : ⋃ k, U k = (↑(∅ : Finset ℂ))ᶜ := by
    simp only [Finset.coe_empty, compl_empty, hUdef]
    exact iUnion_ball_nat_succ 0
  obtain ⟨φ', hφ', z', r, Q, hwz, hr, hr0, hrU, hQC, hlim⟩ :=
    exists_bubble H hH J hJ ∅ U hUo hUm hUsub hUun v hv C hvC w hwU hblow'
      ⟨1, one_pos, fun k γ hγ => by simp at hγ⟩ (Or.inl ⟨B, hwB⟩)
  refine ⟨Q, hQC, fun η hη δ hδ => ?_⟩
  have hφ't : Tendsto φ' atTop atTop := hφ'.tendsto_atTop
  -- the image balls shrink
  have hsmall : ∀ᶠ j in atTop, a (φ' j) * (B + 2) < δ := by
    have h1 : Tendsto (fun j => (B + 2) / ((φ' j : ℝ) + 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun j => 1 / ((φ' j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ't
      have h2 := h0.const_mul (B + 2)
      rw [mul_zero] at h2
      refine h2.congr fun j => ?_
      rw [mul_one_div]
    filter_upwards [h1.eventually (gt_mem_nhds hδ)] with j hj
    refine lt_of_le_of_lt ?_ hj
    simp only [hadef]
    rw [div_mul_eq_mul_div]
    gcongr
    calc s (φ (φ' j)) * (B + 2) ≤ 1 * (B + 2) :=
          mul_le_mul_of_nonneg_right (hs1 _) (by linarith)
      _ = B + 2 := one_mul _
  have hz'b : ∀ᶠ j in atTop, ‖z' j‖ + r j ≤ B + 2 := by
    filter_upwards [hwz.eventually (gt_mem_nhds one_pos), hr0.eventually (gt_mem_nhds one_pos)]
      with j h1 h2
    have := norm_sub_norm_le (w (φ' j)) (z' j)
    have h3 := hwB (φ' j)
    have : ‖z' j‖ ≤ ‖w (φ' j)‖ + ‖w (φ' j) - z' j‖ := by
      have := norm_sub_norm_le (z' j) (w (φ' j)); rw [norm_sub_rev] at this; linarith
    linarith
  -- the energy lower bound
  have hTη : ENNReal.ofReal (Q.T - η) < ENNReal.ofReal Q.T :=
    (ENNReal.ofReal_lt_ofReal_iff Q.T_pos).2 (by linarith)
  have hfr : ∃ᶠ j in atTop, ENNReal.ofReal (Q.T - η) <
      dlambdaEnergy H (ball (z' j) (r j)) (v (φ' j)) :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) (lt_of_lt_of_le hTη hlim)
  have hfr2 : ∃ᶠ j in atTop, ENNReal.ofReal (Q.T - η) < dlambdaEnergy H
      (ball (ζ (φ (φ' j))) (s (φ (φ' j))) ∩ ball (ζ (φ (φ' j))) δ) (u (φ (φ' j))) := by
    refine (hfr.and_eventually (hsmall.and hz'b)).mono fun j ⟨hj, hj1, hj2⟩ => ?_
    refine lt_of_lt_of_le hj ?_
    rw [(hvE (φ' j) (ball (z' j) (r j)) measurableSet_ball (hrU j)).2]
    refine gbqS1_dlambda_mono H _ ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hAU _ x (hrU j hx), ?_⟩
    rw [mem_ball, dist_eq_norm, hAnorm]
    have hx' : ‖x‖ < ‖z' j‖ + r j := by
      have := mem_ball.1 hx
      rw [dist_eq_norm] at this
      have := norm_sub_norm_le x (z' j)
      linarith
    calc a (φ' j) * ‖x‖ ≤ a (φ' j) * (B + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (hapos _).le
      _ < δ := hj1
  exact (hφ.comp hφ').tendsto_atTop.frequently hfr2

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V n → V n →L[ℝ] V n) (hJ : IsCompatibleXiStructure H J)
    (u : ℕ → ℂ → V n) (ζ : ℕ → ℂ) (s : ℕ → ℝ) (hs : ∀ k, 0 < s k) (hs1 : ∀ k, s k ≤ 1)
    (hu : ∀ k, IsFiniteEnergyCurve H J (ball (ζ k) (s k)) (u k)) (C : ℝ)
    (hC : ∀ k, energy H (ball (ζ k) (s k)) (u k) ≤ ENNReal.ofReal C)
    (p : ℕ → ℂ) (hp : ∀ k, p k ∈ ball (ζ k) (s k))
    (hblow : Tendsto (fun k => s k * gradNorm H (u k) (p k)) atTop atTop)
    (hB : ∃ B : ℝ, ∀ k, ‖p k - ζ k‖ * gradNorm H (u k) (p k) ≤ B) :
    ∃ Q : ReebOrbit H, Q.T ≤ C ∧ ∀ η > 0, ∀ δ > 0, ∃ᶠ k in atTop,
      ENNReal.ofReal (Q.T - η) < dlambdaEnergy H (ball (ζ k) (s k) ∩ ball (ζ k) δ) (u k) :=
  exists_reebOrbit_frequently_dlambdaEnergy_ball_gt_aux H hH J hJ u ζ s hs hs1 hu C hC p hp hblow hB
