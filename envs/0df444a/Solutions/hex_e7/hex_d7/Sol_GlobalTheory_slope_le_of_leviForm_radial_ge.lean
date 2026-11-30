-- Prove2me | solution 1 for GlobalTheory.slope_le_of_leviForm_radial_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:13:57.01081+00:00
-- url     : https://prove2.me/submissions/59c7c9aa-fc78-4c9c-81fd-b5615cb07283

import Mathlib
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EventuallyDifferentiableAtOfContDiffAtTwo
import Definitions.hex_5f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubharmonicLogConvexityQuotient
import Theorems.hex_8b.hex_5b.Thm_GlobalTheory_deriv_deriv_comp_exp_ge
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
import Theorems.hex_15.hex_56.Thm_GlobalTheory_IsPshC2On_const_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
open Complex Filter Topology ComplexConjugate
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (g : ℝ → ℝ) (δ c : ℝ) (hδ : 0 < δ)
    (hg : ContDiffOn ℝ 2 g (Set.Ioo 0 δ))
    (hL : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < δ → -c ≤ (GlobalTheory.leviForm (fun z : ℂ => g ‖z‖) w 1 1).re)
    (t t₁ : ℝ) (ht : 0 < t) (htt : t < t₁) (ht₁ : t₁ < δ) :
    t * deriv g t + 2 * c * t ^ 2 ≤ (g t₁ + c * t₁ ^ 2 - (g t + c * t ^ 2)) / Real.log (t₁ / t) := by
  set k : ℝ → ℝ := fun r => g (Real.exp r) with hkdef
  set U : Set ℝ := Set.Iio (Real.log δ)
  have hexpU : ∀ s ∈ U, Real.exp s ∈ Set.Ioo 0 δ := fun s hs =>
    ⟨Real.exp_pos s, by rw [← Real.exp_log hδ]; exact Real.exp_lt_exp.mpr hs⟩
  have hkC : ∀ s ∈ U, ContDiffAt ℝ 2 k s := fun s hs =>
    (hg.contDiffAt (isOpen_Ioo.mem_nhds (hexpU s hs))).comp s Real.contDiff_exp.contDiffAt
  have hkD : ∀ s ∈ U, DifferentiableAt ℝ (deriv k) s := by
    intro s hs
    have := (((hkC s hs).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const (1 : ℝ))
    simpa only [fderiv_apply_one_eq_deriv] using this
  set D : ℝ → ℝ := fun s => deriv k s + 2 * c * Real.exp s ^ 2 with hDdef
  set m : ℝ → ℝ := fun s => k s + c * Real.exp s ^ 2 with hmdef
  have hm : ∀ s ∈ U, HasDerivAt m (D s) s := by
    intro s hs
    have h1 : HasDerivAt k (deriv k s) s :=
      ((hkC s hs).differentiableAt two_ne_zero).hasDerivAt
    have h2 : HasDerivAt (fun s => c * Real.exp s ^ 2) (2 * c * Real.exp s ^ 2) s := by
      have := ((Real.hasDerivAt_exp s).mul (Real.hasDerivAt_exp s)).const_mul c
      have e : (fun s => c * Real.exp s ^ 2) = fun y => c * (Real.exp y * Real.exp y) := by
        funext y; ring
      rw [e]; exact this.congr_deriv (by ring)
    exact h1.add h2
  have hDd : ∀ s ∈ U, HasDerivAt D (deriv (deriv k) s + 4 * c * Real.exp s ^ 2) s := by
    intro s hs
    have h1 : HasDerivAt (deriv k) (deriv (deriv k) s) s := (hkD s hs).hasDerivAt
    have h2 : HasDerivAt (fun s => 2 * c * Real.exp s ^ 2) (4 * c * Real.exp s ^ 2) s := by
      have := ((Real.hasDerivAt_exp s).mul (Real.hasDerivAt_exp s)).const_mul (2 * c)
      have e : (fun s => 2 * c * Real.exp s ^ 2) = fun y => 2 * c * (Real.exp y * Real.exp y) := by
        funext y; ring
      rw [e]; exact this.congr_deriv (by ring)
    exact h1.add h2
  have hUo : IsOpen U := isOpen_Iio
  have hDmono : MonotoneOn D U := by
    apply monotoneOn_of_deriv_nonneg (convex_Iio _)
    · exact fun s hs => (hDd s hs).continuousAt.continuousWithinAt
    · rw [hUo.interior_eq]; exact fun s hs => (hDd s hs).differentiableAt.differentiableWithinAt
    · rw [hUo.interior_eq]
      intro s hs
      rw [(hDd s hs).deriv]
      have := deriv_deriv_comp_exp_ge g δ c hδ hg hL s hs
      linarith
  set a := Real.log t
  set b := Real.log t₁
  have hab : a < b := Real.log_lt_log ht htt
  have hbU : b ∈ U := Real.log_lt_log (ht.trans htt) ht₁
  have hIcc : Set.Icc a b ⊆ U := fun x hx => lt_of_le_of_lt hx.2 hbU
  obtain ⟨ξ, hξ, hξeq⟩ := exists_deriv_eq_slope m hab
    (fun x hx => (hm x (hIcc hx)).continuousAt.continuousWithinAt)
    (fun x hx => (hm x (hIcc (Set.Ioo_subset_Icc_self hx))).differentiableAt.differentiableWithinAt)
  rw [(hm ξ (hIcc (Set.Ioo_subset_Icc_self hξ))).deriv] at hξeq
  have haU : a ∈ U := hIcc ⟨le_rfl, hab.le⟩
  have hDa : D a ≤ D ξ := hDmono haU (hIcc (Set.Ioo_subset_Icc_self hξ)) hξ.1.le
  have hka : deriv k a = deriv g t * t := by
    have hgA : DifferentiableAt ℝ g (Real.exp a) :=
      (hg.contDiffAt (isOpen_Ioo.mem_nhds (hexpU a haU))).differentiableAt two_ne_zero
    have := hgA.hasDerivAt.comp a (Real.hasDerivAt_exp a)
    have hk' : HasDerivAt k (deriv g (Real.exp a) * Real.exp a) a := this
    rw [hk'.deriv, Real.exp_log ht]
  have hDa' : D a = t * deriv g t + 2 * c * t ^ 2 := by
    simp only [hDdef, hka, a, Real.exp_log ht]; ring
  have hma : m a = g t + c * t ^ 2 := by simp [hmdef, hkdef, a, Real.exp_log ht]
  have hmb : m b = g t₁ + c * t₁ ^ 2 := by simp [hmdef, hkdef, b, Real.exp_log (ht.trans htt)]
  have hlog : Real.log (t₁ / t) = b - a := Real.log_div (ht.trans htt).ne' ht.ne'
  rw [← hDa', ← hma, ← hmb, hlog, ← hξeq]
  exact hDa
end GlobalTheory
