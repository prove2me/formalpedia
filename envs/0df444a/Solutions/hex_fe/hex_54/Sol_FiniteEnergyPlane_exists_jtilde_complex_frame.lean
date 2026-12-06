-- Prove2me | solution 1 for FiniteEnergyPlane.exists_jtilde_complex_frame
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T17:08:15.978537+00:00
-- url     : https://prove2.me/submissions/11fa8fc5-e5b0-4705-8ccb-3f44b2360203

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib.Tactic
import Theorems.hex_9e.hex_58.Thm_FiniteEnergyPlane_jtilde_apply_radial_reeb_xi
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_e9.hex_3d.Thm_FiniteEnergyPlane_xiFrame_contDiffOn_isInXi_omega0_eq_one
import Theorems.hex_b6.hex_b9.Thm_FiniteEnergyPlane_reeb_spec
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv



/-! Elementary plumbing for `exists_jtilde_complex_frame` (FRM session): bilinearity of `ω₀` on
`V 1`, the coordinates `xiCoordC` in terms of `ω₀`, and the defining property of `scaleToS`. -/

namespace FiniteEnergyPlane

open scoped ContDiff

lemma frm_omega0_eq (u v : V 1) : omega0 u v = HryniewiczCriterion.omega0 u v := by
  simp [omega0, HryniewiczCriterion.omega0, dot, j0, Fin.sum_univ_four]; ring

lemma frm_om_add_left (u v w : V 1) : omega0 (u + v) w = omega0 u w + omega0 v w := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.add_apply]; ring
lemma frm_om_add_right (u v w : V 1) : omega0 w (u + v) = omega0 w u + omega0 w v := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.add_apply]; ring
lemma frm_om_sub_left (u v w : V 1) : omega0 (u - v) w = omega0 u w - omega0 v w := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.sub_apply]; ring
lemma frm_om_sub_right (u v w : V 1) : omega0 w (u - v) = omega0 w u - omega0 w v := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.sub_apply]; ring
lemma frm_om_smul_left (a : ℝ) (u w : V 1) : omega0 (a • u) w = a * omega0 u w := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.smul_apply, smul_eq_mul]; ring
lemma frm_om_smul_right (a : ℝ) (u w : V 1) : omega0 w (a • u) = a * omega0 w u := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.smul_apply, smul_eq_mul]; ring
lemma frm_om_neg_right (u w : V 1) : omega0 w (-u) = - omega0 w u := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.neg_apply]; ring
lemma frm_om_anti (u v : V 1) : omega0 u v = - omega0 v u := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0]; ring
lemma frm_om_self (u : V 1) : omega0 u u = 0 := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0]; ring
lemma frm_om_zero_right (u : V 1) : omega0 u 0 = 0 := by
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0, Pi.zero_apply]; ring

lemma frm_liouvilleCLM_apply (x v : V 1) : liouvilleCLM x v = liouville x v := by
  unfold liouvilleCLM liouville omega0 dot
  simp [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => by ring)

/-- The first frame vector `Z₁` of `ξ`, transported to `V 1`. -/
noncomputable abbrev frmZ1 (H : V 1 → ℝ) (x : V 1) : V 1 :=
  ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 x))

/-- The second frame vector `Z₂` of `ξ`, transported to `V 1`. -/
noncomputable abbrev frmZ2 (H : V 1 → ℝ) (x : V 1) : V 1 :=
  ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 x))

lemma frm_xiCoordC (H : V 1 → ℝ) (x v : V 1) :
    xiCoordC H x v = ⟨omega0 v (frmZ2 H x), omega0 (frmZ1 H x) v⟩ := by
  simp only [xiCoordC, HryniewiczCriterion.xiCoords, frm_omega0_eq, frmZ1, frmZ2]
  rfl

lemma frm_scale_spec {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) : 0 < scaleToS H y ∧ H (scaleToS H y • y) = 1 := by
  have hex : ∃ r : ℝ, 0 < r ∧ H (r • y) = 1 := (hH.2.1 y hy).exists
  unfold scaleToS
  rw [dif_pos hex]
  exact Classical.choose_spec hex

lemma frm_scale_unique {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (y : V n)
    (hy : y ≠ 0) (t : ℝ) (ht : 0 < t) (hHt : H (t • y) = 1) : scaleToS H y = t := by
  obtain ⟨r, _, hu⟩ := hH.2.1 y hy
  rw [hu t ⟨ht, hHt⟩, hu (scaleToS H y) (frm_scale_spec H hH y hy)]

/-- On `S`, `scaleToS = 1` and `proj = id`. -/
lemma frm_scale_one {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V n)
    (hx : H x = 1) : scaleToS H x = 1 ∧ proj H x = x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hH.2.2 0 hx
    simp at this
  have h1 : scaleToS H x = 1 := frm_scale_unique H hH x hx0 1 one_pos (by simpa using hx)
  exact ⟨h1, by simp [proj, h1]⟩

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-! ### Smoothness plumbing -/

lemma frm_j0_contDiff : ContDiff ℝ ∞ (j0 : V 1 → V 1) := by
  refine contDiff_pi.2 (fun k => ?_)
  show ContDiff ℝ ∞ (fun v : V 1 => j0 v k)
  simp only [j0]
  split_ifs
  · exact (contDiff_apply ℝ ℝ _).neg
  · exact contDiff_apply ℝ ℝ _

lemma frm_hamVF_contDiff (H : V 1 → ℝ) (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (hamVF H) :=
  frm_j0_contDiff.comp (contDiff_pi.2 fun k =>
    (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

lemma frm_liouvilleCLM_contDiff : ContDiff ℝ ∞ (liouvilleCLM : V 1 → V 1 →L[ℝ] ℝ) := by
  unfold liouvilleCLM
  refine ContDiff.const_smul _ (ContDiff.sum (fun k _ => ?_))
  exact ((contDiff_apply ℝ ℝ k).comp frm_j0_contDiff).smul contDiff_const

lemma frm_reeb_contDiffAt (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H) (x : V 1)
    (hx : x ∈ energySurface H) : ContDiffAt ℝ ∞ (reeb H) x := by
  have hpos := (reeb_spec H hH x hx).1
  have hL : (fun x => liouville x (hamVF H x)) = fun x => liouvilleCLM x (hamVF H x) := by
    funext x; rw [frm_liouvilleCLM_apply]
  have hc : ContDiff ℝ ∞ (fun x => liouville x (hamVF H x)) := by
    rw [hL]; exact frm_liouvilleCLM_contDiff.clm_apply (frm_hamVF_contDiff H hH.1)
  unfold reeb
  exact (hc.contDiffAt.inv hpos.ne').smul (frm_hamVF_contDiff H hH.1).contDiffAt

lemma frm_om_continuousOn {f g : V 1 → V 1} {s : Set (V 1)} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun x => omega0 (f x) (g x)) s := by
  have hf' : ∀ i, ContinuousOn (fun x => f x i) s := fun i => (continuous_apply i).comp_continuousOn hf
  have hg' : ∀ i, ContinuousOn (fun x => g x i) s := fun i => (continuous_apply i).comp_continuousOn hg
  simp only [frm_omega0_eq, HryniewiczCriterion.omega0]
  exact ((((hf' _).mul (hg' _)).sub ((hf' _).mul (hg' _))).add ((hf' _).mul (hg' _))).sub
    ((hf' _).mul (hg' _))

/-! ### The frame -/

/-- The lifted Reeb vector `r⁻¹ R(x)` at `y`. -/
noncomputable def frmE2 (H : V 1 → ℝ) (y : V 1) : V 1 := (scaleToS H y)⁻¹ • reeb H (proj H y)

/-- The frame `Φ y (w₁, w₂) = Re w₁ ∂ₐ + Im w₁ r⁻¹R + Re w₂ Z₁ + Im w₂ J Z₁`. -/
noncomputable def frmPhi (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (y : V 1) :
    (ℂ × ℂ) →L[ℝ] V 1 :=
  (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight ((2 : ℝ) • y) +
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight (frmE2 H y) +
    (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight (frmZ1 H (proj H y)) +
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).smulRight
      (J (proj H y) (frmZ1 H (proj H y)))

lemma frmPhi_apply (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (y : V 1) (w : ℂ × ℂ) :
    frmPhi H J y w = w.1.re • ((2 : ℝ) • y) + w.1.im • frmE2 H y +
      w.2.re • frmZ1 H (proj H y) + w.2.im • J (proj H y) (frmZ1 H (proj H y)) := by
  simp [frmPhi]

section Facts

variable {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {J : V 1 → V 1 →L[ℝ] V 1}
  (hJ : IsCompatibleXiStructure H J)
include hH hJ

/-- The frame facts at a point of `S`. -/
lemma frm_facts {x : V 1} (hx : x ∈ energySurface H) :
    IsInXi H x (frmZ1 H x) ∧ IsInXi H x (J x (frmZ1 H x)) ∧
      J x (J x (frmZ1 H x)) = -frmZ1 H x ∧ 0 < omega0 (frmZ1 H x) (J x (frmZ1 H x)) ∧
      omega0 (frmZ1 H x) (frmZ2 H x) = 1 := by
  obtain ⟨hZ, -, h12⟩ := (xiFrame_contDiffOn_isInXi_omega0_eq_one H hH.1).2.2 x (hH.2.2 x hx)
  obtain ⟨hJZ, hJJ, hpos, -⟩ := hJ.2 x hx _ _ hZ hZ
  have h12' : omega0 (frmZ1 H x) (frmZ2 H x) = 1 := h12
  have hZ0 : frmZ1 H x ≠ 0 := by
    intro h; rw [h] at h12'
    simp [frm_omega0_eq, HryniewiczCriterion.omega0] at h12'
  exact ⟨hZ, hJZ, hJJ, hpos hZ0, h12'⟩

lemma frmPhi_injective {y : V 1} (hy : y ≠ 0) : Function.Injective (frmPhi H J y) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [frmPhi_apply] at hw
  simp only [frmE2] at hw
  obtain ⟨hr, hHx⟩ := frm_scale_spec H hH y hy
  have hx : proj H y = scaleToS H y • y := rfl
  have hS : proj H y ∈ energySurface H := hHx
  obtain ⟨hZ, hJZ, -, hpos, -⟩ := frm_facts hH hJ hS
  obtain ⟨-, hlR, hdR, -⟩ := reeb_spec H hH _ hS
  set r := scaleToS H y
  set x := proj H y
  have hD : 0 < fderiv ℝ H x x := hH.2.2 x hS
  have hDy : fderiv ℝ H x x = r * fderiv ℝ H x y := by
    have h := map_smul (fderiv ℝ H x) r y
    rw [smul_eq_mul, ← hx] at h
    exact h
  have hdy0 : fderiv ℝ H x y ≠ 0 := by
    intro h; rw [h, mul_zero] at hDy; linarith
  have hly : omega0 x y = 0 := by rw [hx, frm_om_smul_left, frm_om_self, mul_zero]
  have hlR2 : omega0 x (reeb H x) = 2 := by unfold liouville at hlR; linarith
  have hlZ : omega0 x (frmZ1 H x) = 0 := by have := hZ.1; unfold liouville at this; linarith
  have hlJZ : omega0 x (J x (frmZ1 H x)) = 0 := by
    have := hJZ.1; unfold liouville at this; linarith
  -- the `∂ₐ` coefficient
  have ha : w.1.re = 0 := by
    have h := congrArg (fderiv ℝ H x) hw
    simp only [map_add, map_smul, smul_eq_mul, map_zero, frmE2, hdR, hZ.2, hJZ.2] at h
    have : w.1.re * (2 * fderiv ℝ H x y) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd h1 (mul_ne_zero two_ne_zero hdy0)
  -- the Reeb coefficient
  have hb : w.1.im = 0 := by
    have h := congrArg (fun v => omega0 x v) hw
    simp only [frm_om_add_right, frm_om_smul_right, frm_om_zero_right, frmE2, hly, hlR2, hlZ,
      hlJZ] at h
    have : w.1.im * (r⁻¹ * 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd h1 (mul_ne_zero (inv_ne_zero hr.ne') two_ne_zero)
  rw [ha, hb, zero_smul, zero_smul, zero_add, zero_add] at hw
  have hd : w.2.im = 0 := by
    have h := congrArg (fun v => omega0 (frmZ1 H x) v) hw
    simp only [frm_om_add_right, frm_om_smul_right, frm_om_zero_right, frm_om_self] at h
    have : w.2.im * omega0 (frmZ1 H x) (J x (frmZ1 H x)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd h1 hpos.ne'
  rw [hd, zero_smul, add_zero] at hw
  have hc : w.2.re = 0 := by
    rcases smul_eq_zero.1 hw with h1 | h1
    · exact h1
    · rw [h1, map_zero, frm_om_self] at hpos; exact absurd hpos (lt_irrefl 0)
  exact Prod.ext (Complex.ext ha hb) (Complex.ext hc hd)

lemma frmPhi_bijective {y : V 1} (hy : y ≠ 0) : Function.Bijective (frmPhi H J y) := by
  have hinj := frmPhi_injective hH hJ hy
  refine ⟨hinj, ?_⟩
  have hrank : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (V 1) := by
    rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_fin_fun]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
    (f := ((frmPhi H J y : (ℂ × ℂ) →L[ℝ] V 1) : (ℂ × ℂ) →ₗ[ℝ] V 1))).1 hinj

/-- `Φ y` as a continuous linear equivalence. -/
noncomputable def frmEquiv {y : V 1} (hy : y ≠ 0) : (ℂ × ℂ) ≃L[ℝ] V 1 :=
  (LinearEquiv.ofBijective ((frmPhi H J y : (ℂ × ℂ) →L[ℝ] V 1) : (ℂ × ℂ) →ₗ[ℝ] V 1)
    (frmPhi_bijective hH hJ hy)).toContinuousLinearEquiv

lemma frmEquiv_coe {y : V 1} (hy : y ≠ 0) :
    ((frmEquiv hH hJ hy : (ℂ × ℂ) ≃L[ℝ] V 1) : (ℂ × ℂ) →L[ℝ] V 1) = frmPhi H J y := by
  ext w <;> rfl

end Facts

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem exists_jtilde_complex_frame_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ∃ (Φ : V 1 → (ℂ × ℂ) →L[ℝ] V 1) (Ψ : V 1 → V 1 →L[ℝ] (ℂ × ℂ)) (σ : V 1 → ℂ),
      ContDiffOn ℝ ∞ Φ {y | y ≠ 0} ∧ ContDiffOn ℝ ∞ Ψ {y | y ≠ 0} ∧
      (∀ y : V 1, y ≠ 0 → ∀ w : ℂ × ℂ, Ψ y (Φ y w) = w) ∧
      (∀ y : V 1, y ≠ 0 → ∀ v : V 1, Φ y (Ψ y v) = v) ∧
      (∀ y : V 1, y ≠ 0 → ∀ w : ℂ × ℂ, Φ y (Complex.I • w) = Jtilde H J y (Φ y w)) ∧
      ContinuousOn σ (energySurface H) ∧ (∀ x ∈ energySurface H, 0 < (σ x).im) ∧
      ∀ x ∈ energySurface H, ∀ v : V 1, fderiv ℝ H x v = 0 →
        (Ψ x v).1 = Complex.I * (liouville x v : ℂ) ∧
        xiCoordC H x (piXi H x v) = ((Ψ x v).2.re : ℂ) + ((Ψ x v).2.im : ℂ) * σ x := by
  set s : Set (V 1) := {y | y ≠ 0} with hs
  obtain ⟨-, hproj, haC, hPS, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hS : ∀ y ∈ s, proj H y ∈ energySurface H := fun y hy => (hPS y hy).1
  obtain ⟨hZc, hZ2c, -⟩ := xiFrame_contDiffOn_isInXi_omega0_eq_one H hH.1
  -- smoothness of the four frame vectors
  have hreeb : ContDiffOn ℝ ∞ (fun y => reeb H (proj H y)) s := fun y hy =>
    (frm_reeb_contDiffAt H hH _ (hS y hy)).comp_contDiffWithinAt y (hproj y hy)
  have hE2 : ContDiffOn ℝ ∞ (frmE2 H) s := by
    have h : ContDiffOn ℝ ∞ (fun y => Real.exp (2 * aCoord H y) • reeb H (proj H y)) s :=
      (ContDiff.comp_contDiffOn Real.contDiff_exp (contDiffOn_const.mul haC)).smul hreeb
    refine h.congr (fun y hy => ?_)
    have hr := (frm_scale_spec H hH y hy).1
    simp only [frmE2, aCoord]
    rw [show 2 * (-Real.log (scaleToS H y) / 2) = -Real.log (scaleToS H y) by ring, Real.exp_neg,
      Real.exp_log hr]
  have hZp : ContDiffOn ℝ ∞ (fun y => frmZ1 H (proj H y)) s :=
    hZc.comp hproj (fun y hy => hH.2.2 _ (hS y hy))
  have hJZp : ContDiffOn ℝ ∞ (fun y => J (proj H y) (frmZ1 H (proj H y))) s :=
    (hJ.1.comp_contDiffOn hproj).clm_apply hZp
  have hΦ : ContDiffOn ℝ ∞ (frmPhi H J) s := by
    show ContDiffOn ℝ ∞ (fun y => frmPhi H J y) s
    simp only [frmPhi]
    exact (((contDiffOn_const.smulRight (contDiff_const_smul _).contDiffOn).add
      (contDiffOn_const.smulRight hE2)).add (contDiffOn_const.smulRight hZp)).add
      (contDiffOn_const.smulRight hJZp)
  have hinv : ∀ y : V 1, ∀ hy : y ≠ 0, ContinuousLinearMap.inverse (frmPhi H J y) =
      ((frmEquiv hH hJ hy).symm : V 1 →L[ℝ] (ℂ × ℂ)) := by
    intro y hy
    rw [← frmEquiv_coe hH hJ hy, ContinuousLinearMap.inverse_equiv]
  have hΨΦ : ∀ y : V 1, y ≠ 0 → ∀ w : ℂ × ℂ,
      ContinuousLinearMap.inverse (frmPhi H J y) (frmPhi H J y w) = w := by
    intro y hy w
    rw [hinv y hy]
    conv_lhs => rw [← frmEquiv_coe hH hJ hy]
    simp
  have hΦΨ : ∀ y : V 1, y ≠ 0 → ∀ v : V 1,
      frmPhi H J y (ContinuousLinearMap.inverse (frmPhi H J y) v) = v := by
    intro y hy v
    rw [hinv y hy]
    conv_lhs => rw [← frmEquiv_coe hH hJ hy]
    simp
  refine ⟨frmPhi H J, fun y => ContinuousLinearMap.inverse (frmPhi H J y),
    fun x => xiCoordC H x (J x (frmZ1 H x)), hΦ, ?_, hΨΦ, hΦΨ, ?_, ?_, ?_, ?_⟩
  · -- smoothness of the inverse family
    intro y hy
    have hg : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (frmPhi H J y) := by
      rw [← frmEquiv_coe hH hJ hy]; exact contDiffAt_map_inverse _
    exact hg.comp_contDiffWithinAt y (hΦ y hy)
  · -- complex linearity for `J̃`
    intro y hy w
    obtain ⟨hA1, hA2, hA3⟩ := jtilde_apply_radial_reeb_xi H hH J y hy
    obtain ⟨hZ, hJZ, hJJ, -, -⟩ := frm_facts hH hJ (hS y hy)
    rw [frmPhi_apply, frmPhi_apply]
    simp only [frmE2] at *
    rw [map_add, map_add, map_add, map_smul (Jtilde H J y) w.1.re ((2 : ℝ) • y),
      map_smul (Jtilde H J y) w.1.im, map_smul (Jtilde H J y) w.2.re,
      map_smul (Jtilde H J y) w.2.im, hA1, hA2, hA3 _ hZ, hA3 _ hJZ, hJJ]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.I_mul_re, Complex.I_mul_im,
      neg_smul, smul_neg]
    abel
  · -- continuity of `σ`
    have hU : energySurface H ⊆ {y | 0 < fderiv ℝ H y y} := fun x hx => hH.2.2 x hx
    have hZ1 : ContinuousOn (frmZ1 H) (energySurface H) := (hZc.continuousOn).mono hU
    have hZ2 : ContinuousOn (frmZ2 H) (energySurface H) := (hZ2c.continuousOn).mono hU
    have hJZ : ContinuousOn (fun x => J x (frmZ1 H x)) (energySurface H) :=
      (hJ.1.continuous.continuousOn).clm_apply hZ1
    have ha := frm_om_continuousOn hJZ hZ2
    have hb := frm_om_continuousOn hZ1 hJZ
    have heq : (fun x => xiCoordC H x (J x (frmZ1 H x))) = fun x =>
        ((omega0 (J x (frmZ1 H x)) (frmZ2 H x) : ℝ) : ℂ) +
          ((omega0 (frmZ1 H x) (J x (frmZ1 H x)) : ℝ) : ℂ) * Complex.I := by
      funext x
      rw [frm_xiCoordC]
      apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.continuous_ofReal.comp_continuousOn ha).add
      ((Complex.continuous_ofReal.comp_continuousOn hb).mul continuousOn_const)
  · -- positivity of `Im σ`
    intro x hx
    show 0 < (xiCoordC H x (J x (frmZ1 H x))).im
    rw [frm_xiCoordC]
    exact (frm_facts hH hJ hx).2.2.2.1
  · -- the coordinates on `T S`
    intro x hx v hdv
    have hx0 : x ≠ 0 := by
      rintro rfl
      have := hH.2.2 0 hx
      simp at this
    obtain ⟨h1, hp⟩ := frm_scale_one H hH x hx
    obtain ⟨hZ, hJZ, -, -, h12⟩ := frm_facts hH hJ hx
    obtain ⟨-, hlR, hdR, -⟩ := reeb_spec H hH x hx
    have hD : 0 < fderiv ℝ H x x := hH.2.2 x hx
    have hlR2 : omega0 x (reeb H x) = 2 := by unfold liouville at hlR; linarith
    have hlZ : omega0 x (frmZ1 H x) = 0 := by have := hZ.1; unfold liouville at this; linarith
    have hlJZ : omega0 x (J x (frmZ1 H x)) = 0 := by
      have := hJZ.1; unfold liouville at this; linarith
    have hv' := hΦΨ x hx0 v
    generalize ContinuousLinearMap.inverse (frmPhi H J x) v = w at hv' ⊢
    rw [frmPhi_apply] at hv'
    simp only [frmE2, h1, hp, inv_one, one_smul] at hv'
    have ha : w.1.re = 0 := by
      have h := congrArg (fderiv ℝ H x) hv'
      simp only [map_add, map_smul, smul_eq_mul, hdR, hZ.2, hJZ.2, hdv] at h
      have : w.1.re * (2 * fderiv ℝ H x x) = 0 := by linarith
      rcases mul_eq_zero.1 this with h2 | h2
      · exact h2
      · exact absurd h2 (by positivity)
    have hb : w.1.im = liouville x v := by
      have h := congrArg (fun u => omega0 x u) hv'
      simp only [frm_om_add_right, frm_om_smul_right, frm_om_self, hlR2, hlZ, hlJZ] at h
      unfold liouville; rw [← h]; ring
    refine ⟨?_, ?_⟩
    · apply Complex.ext <;> simp [ha, hb]
    · have hpi : piXi H x v = w.2.re • frmZ1 H x + w.2.im • J x (frmZ1 H x) := by
        unfold piXi
        rw [← hb]
        conv_lhs => rw [← hv']
        rw [ha]
        simp only [zero_smul, zero_add]
        abel
      rw [hpi]; simp only [frm_xiCoordC]
      have h12' : omega0 (frmZ1 H x) (frmZ2 H x) = 1 := h12
      apply Complex.ext
      · simp only [frm_om_add_left, frm_om_smul_left, h12', Complex.add_re, Complex.ofReal_re,
          Complex.mul_re, Complex.ofReal_im]
        ring
      · simp only [frm_om_add_right, frm_om_smul_right, frm_om_self, Complex.add_im,
          Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re]
        ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) :
    ∃ (Φ : V 1 → (ℂ × ℂ) →L[ℝ] V 1) (Ψ : V 1 → V 1 →L[ℝ] (ℂ × ℂ)) (σ : V 1 → ℂ),
      ContDiffOn ℝ ∞ Φ {y | y ≠ 0} ∧ ContDiffOn ℝ ∞ Ψ {y | y ≠ 0} ∧
      (∀ y : V 1, y ≠ 0 → ∀ w : ℂ × ℂ, Ψ y (Φ y w) = w) ∧
      (∀ y : V 1, y ≠ 0 → ∀ v : V 1, Φ y (Ψ y v) = v) ∧
      (∀ y : V 1, y ≠ 0 → ∀ w : ℂ × ℂ, Φ y (Complex.I • w) = Jtilde H J y (Φ y w)) ∧
      ContinuousOn σ (energySurface H) ∧ (∀ x ∈ energySurface H, 0 < (σ x).im) ∧
      ∀ x ∈ energySurface H, ∀ v : V 1, fderiv ℝ H x v = 0 →
        (Ψ x v).1 = Complex.I * (liouville x v : ℂ) ∧
        xiCoordC H x (piXi H x v) = ((Ψ x v).2.re : ℂ) + ((Ψ x v).2.im : ℂ) * σ x :=
  exists_jtilde_complex_frame_aux H hH J hJ
