-- Prove2me | solution 1 for FiniteEnergyPlane.contDiffOn_closedBall_succ_of_fderiv_I_mul
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T21:23:58.961007+00:00
-- url     : https://prove2.me/submissions/ceae8918-078e-4fba-8cd5-58a33dbc481b

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

lemma regrad_clm_apply (L : ℂ →L[ℝ] ℂ) (h : ℂ) : L h = h.re • L 1 + h.im • L Complex.I := by
  have : h = h.re • (1 : ℂ) + h.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_smul, map_smul]

/-- The candidate differential. -/
noncomputable def regradG (U H : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight ((z.re * H z - Complex.I * U z) / z) +
    Complex.imCLM.smulRight ((U z + z.im * H z) / z)

lemma regradG_apply (U H : ℂ → ℂ) (z h : ℂ) :
    regradG U H z h = h.re • ((z.re * H z - Complex.I * U z) / z) +
      h.im • ((U z + z.im * H z) / z) := by
  simp [regradG]

lemma regrad_fderiv_eq (v U H : ℂ → ℂ) (z : ℂ) (hz : z ≠ 0)
    (hU : fderiv ℝ v z (Complex.I * z) = U z) (hH : ds v z + Complex.I * dt v z = H z) :
    fderiv ℝ v z = regradG U H z := by
  set a := fderiv ℝ v z 1 with ha
  set b := fderiv ℝ v z Complex.I with hb
  have hIz : fderiv ℝ v z (Complex.I * z) = (-z.im : ℝ) • a + z.re • b := by
    rw [regrad_clm_apply]; simp [ha, hb]
  have hH' : a + Complex.I * b = H z := hH
  have hzre : (z.re : ℂ) + z.im * Complex.I = z := Complex.re_add_im z
  have hU2 : U z = -(z.im : ℂ) * a + z.re * b := by
    rw [← hU, hIz]; simp only [Complex.real_smul]; push_cast; ring
  have e1 : b = (U z + z.im * H z) / z := by
    rw [eq_div_iff hz]
    linear_combination (-1 : ℂ) * hU2 + (z.im : ℂ) * hH' + (-b) * hzre
  have e2 : a = (z.re * H z - Complex.I * U z) / z := by
    rw [eq_div_iff hz]
    linear_combination Complex.I * hU2 + (z.re : ℂ) * hH' + (-a) * hzre
  ext1 h
  rw [regrad_clm_apply, regradG_apply, ← ha, ← hb, e1, e2]

lemma regradG_contDiffOn (m : ℕ) (U H : ℂ → ℂ)
    (hU : ContDiffOn ℝ m U (closedBall 0 1)) (hH : ContDiffOn ℝ m H (closedBall 0 1)) :
    ContDiffOn ℝ m (regradG U H) (closedBall 0 1 \ {0}) := by
  have hU' : ContDiffOn ℝ m U (closedBall 0 1 \ {0}) := hU.mono Set.diff_subset
  have hH' : ContDiffOn ℝ m H (closedBall 0 1 \ {0}) := hH.mono Set.diff_subset
  have hinv : ContDiffOn ℝ m (fun z : ℂ => z⁻¹) (closedBall 0 1 \ {0}) := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    exact ((contDiffAt_inv ℂ hz0).restrict_scalars ℝ).contDiffWithinAt
  have hre : ContDiffOn ℝ m (fun z : ℂ => (z.re : ℂ)) (closedBall 0 1 \ {0}) :=
    (Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).contDiffOn
  have him : ContDiffOn ℝ m (fun z : ℂ => (z.im : ℂ)) (closedBall 0 1 \ {0}) :=
    (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).contDiffOn
  rw [contDiffOn_clm_apply]
  intro h
  simp only [regradG_apply, div_eq_mul_inv, Complex.real_smul]
  refine (contDiffOn_const.mul ((((hre.mul hH').sub (contDiffOn_const.mul hU')).mul hinv))).add
    (contDiffOn_const.mul (((hU'.add (him.mul hH')).mul hinv)))

theorem contDiffOn_closedBall_succ_of_fderiv_I_mul_aux (m : ℕ) (v U H : ℂ → ℂ)
    (hv : ContinuousOn v (closedBall 0 1)) (hv' : ContDiffOn ℝ ∞ v (ball 0 1))
    (hU : ContDiffOn ℝ m U (closedBall 0 1)) (hH : ContDiffOn ℝ m H (closedBall 0 1))
    (hUv : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ v z (Complex.I * z) = U z)
    (hHv : ∀ z ∈ ball (0 : ℂ) 1, ds v z + Complex.I * dt v z = H z) :
    ContDiffOn ℝ (m + 1 : ℕ) v (closedBall 0 1) := by
  classical
  set G := regradG U H with hGdef
  have hGc := regradG_contDiffOn m U H hU hH
  have hdiffb : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ v z := fun z hz =>
    ((hv'.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
  have hfG : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → fderiv ℝ v z = G z := fun z hz hz0 =>
    regrad_fderiv_eq v U H z hz0 (hUv z hz) (hHv z hz)
  set G' : ℂ → ℂ →L[ℝ] ℂ := fun z => if z ∈ ball (0 : ℂ) 1 then fderiv ℝ v z else G z with hG'
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  -- derivative within the closed ball
  have hder : ∀ x ∈ closedBall (0 : ℂ) 1, HasFDerivWithinAt v (G' x) (closedBall 0 1) x := by
    intro x hx
    by_cases hxb : x ∈ ball (0 : ℂ) 1
    · simp only [hG', hxb, if_true]
      exact (hdiffb x hxb).hasFDerivAt.hasFDerivWithinAt
    · simp only [hG', hxb, if_false]
      have hx0 : x ≠ 0 := by rintro rfl; exact hxb (mem_ball_self one_pos)
      rw [← hcl]
      refine hasFDerivWithinAt_closure_of_tendsto_fderiv
        (fun z hz => (hdiffb z hz).differentiableWithinAt) (convex_ball 0 1) isOpen_ball
        (fun y hy => ((hv y (hcl ▸ hy)).mono ball_subset_closedBall)) ?_
      have hmem : ({0}ᶜ : Set ℂ) ∈ 𝓝[ball 0 1] x :=
        mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hx0)
      have hGt : Tendsto G (𝓝[ball 0 1] x) (𝓝 (G x)) := by
        rw [← nhdsWithin_inter_of_mem hmem]
        have hc : ContinuousWithinAt G (closedBall 0 1 \ {0}) x :=
          (hGc.continuousOn) x ⟨hx, hx0⟩
        exact hc.tendsto.mono_left (nhdsWithin_mono _ (fun y hy =>
          ⟨ball_subset_closedBall hy.2, hy.1⟩))
      refine hGt.congr' ?_
      filter_upwards [self_mem_nhdsWithin, hmem] with y hy hy0
      exact (hfG y hy hy0).symm
  have huniq : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall 0 one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  have hfw : ∀ x ∈ closedBall (0 : ℂ) 1, fderivWithin ℝ v (closedBall 0 1) x = G' x :=
    fun x hx => (hder x hx).fderivWithin (huniq x hx)
  -- smoothness of G'
  have hG'c : ContDiffOn ℝ m G' (closedBall 0 1) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      have hfd : ContDiffOn ℝ m (fderiv ℝ v) (ball 0 1) :=
        hv'.fderiv_of_isOpen isOpen_ball (by exact_mod_cast le_top)
      have h1 : ContDiffAt ℝ m (fderiv ℝ v) 0 :=
        hfd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
      refine h1.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds
          (isOpen_ball.mem_nhds (mem_ball_self (one_pos : (0:ℝ) < 1)))] with y hy
        simp only [hG', if_pos hy]
      · simp only [hG', if_pos (mem_ball_self (one_pos : (0:ℝ) < 1))]
    · have hmem : ({0}ᶜ : Set ℂ) ∈ 𝓝[closedBall 0 1] x :=
        mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hx0)
      rw [← contDiffWithinAt_inter' hmem]
      have h1 : ContDiffWithinAt ℝ m G (closedBall 0 1 ∩ {0}ᶜ) x := by
        have := hGc x ⟨hx, hx0⟩
        simpa [Set.diff_eq] using this
      refine h1.congr (fun y hy => ?_) ?_
      · by_cases hyb : y ∈ ball (0 : ℂ) 1
        · simp only [hG', if_pos hyb, hfG y hyb hy.2]
        · simp only [hG', if_neg hyb]
      · by_cases hxb : x ∈ ball (0 : ℂ) 1
        · simp only [hG', if_pos hxb, hfG x hxb hx0]
        · simp only [hG', if_neg hxb]
  have hcast : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by push_cast; rfl
  rw [hcast, contDiffOn_succ_iff_fderivWithin huniq]
  refine ⟨fun x hx => (hder x hx).differentiableWithinAt, fun h => ?_, hG'c.congr hfw⟩
  exact absurd h (by simp)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (m : ℕ) (v U H : ℂ → ℂ)
    (hv : ContinuousOn v (closedBall 0 1)) (hv' : ContDiffOn ℝ ∞ v (ball 0 1))
    (hU : ContDiffOn ℝ m U (closedBall 0 1)) (hH : ContDiffOn ℝ m H (closedBall 0 1))
    (hUv : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ v z (Complex.I * z) = U z)
    (hHv : ∀ z ∈ ball (0 : ℂ) 1, ds v z + Complex.I * dt v z = H z) :
    ContDiffOn ℝ (m + 1 : ℕ) v (closedBall 0 1) :=
  contDiffOn_closedBall_succ_of_fderiv_I_mul_aux m v U H hv hv' hU hH hUv hHv
