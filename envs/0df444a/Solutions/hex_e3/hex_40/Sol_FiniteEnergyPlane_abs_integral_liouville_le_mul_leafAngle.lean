-- Prove2me | solution 1 for FiniteEnergyPlane.abs_integral_liouville_le_mul_leafAngle
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T16:34:14.155857+00:00
-- url     : https://prove2.me/submissions/32abc230-0964-4bb9-8d46-adb331d622ac

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Theorems.hex_ee.hex_4d.Thm_FlowCalculus_exists_continuous_bijective_complete_flow
import Theorems.hex_26.hex_a9.Thm_FlowCalculus_contDiff_complete_solution_family
import Theorems.hex_85.hex_86.Thm_FiniteEnergyPlane_contDiff_charField
import Theorems.hex_26.hex_1f.Thm_FiniteEnergyPlane_exists_exitTime_of_leavesRadiateFrom
import Theorems.hex_fd.hex_3f.Thm_FiniteEnergyPlane_hasDerivAt_wedge_flow
import Theorems.hex_e0.hex_e8.Thm_ImplicitCalculus_contDiffAt_continuous_solution
import Theorems.hex_06.hex_d7.Thm_FiniteEnergyPlane_differentiableAt_of_differentiableAt_ccwLoop_comp
import Theorems.hex_27.hex_33.Thm_FiniteEnergyPlane_eq_mul_exp_integral_of_hasDerivAt_mul



/-! LAE e340443c (leaf of B3 d0fe0546): the action of a transverse curve is bounded by the leaf angle. -/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Real

/-- The final comparison: a continuous nonvanishing density `A` dominated by `C · L'` in the sense
below has integral bounded by `C |L b - L a|`. -/
theorem gblae_final (A L : ℝ → ℝ) (a b C : ℝ) (hab : a ≤ b) (hC0 : 0 ≤ C) (hAc : Continuous A)
    (hLc : ContinuousOn L (Icc a b)) (hcα : ∀ t ∈ Icc a b, A t ≠ 0)
    (hpt : ∀ t ∈ Ioo a b, HasDerivAt L (deriv L t) t ∧
      (0 < A t → 0 < deriv L t ∧ A t ≤ C * deriv L t) ∧
      (A t < 0 → deriv L t < 0 ∧ C * deriv L t ≤ A t)) :
    |∫ t in a..b, A t| ≤ C * |L b - L a| := by
  -- the sign of the action density is constant
  have hsign : (∀ t ∈ Icc a b, 0 < A t) ∨ (∀ t ∈ Icc a b, A t < 0) := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨t1, ht1, h1⟩, ⟨t2, ht2, h2⟩⟩ := hcon
    have h1' : A t1 < 0 := lt_of_le_of_ne h1 (hcα t1 ht1)
    have h2' : 0 < A t2 := lt_of_le_of_ne h2 (Ne.symm (hcα t2 ht2))
    obtain ⟨t, htI, ht0⟩ := isPreconnected_Icc.intermediate_value ht1 ht2 hAc.continuousOn
      ⟨h1'.le, h2'.le⟩
    exact hcα t htI ht0
  have hint : ∀ x, HasDerivAt (fun u => ∫ s in a..u, A s) (A x) x := fun x =>
    (hAc.integral_hasStrictDerivAt a x).hasDerivAt
  have hintc : Continuous fun u => ∫ s in a..u, A s :=
    continuous_iff_continuousAt.2 fun x => (hint x).continuousAt
  rcases hsign with hpos | hneg
  · set φ : ℝ → ℝ := fun u => C * L u - ∫ s in a..u, A s with hφ
    have hmono : MonotoneOn φ (Icc a b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
        ((hLc.const_smul C).sub hintc.continuousOn) (f' := fun x => C * deriv L x - A x) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (((hpt x hx).1.const_mul C).sub (hint x)).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have := ((hpt x hx).2.1 (hpos x (Ioo_subset_Icc_self hx))).2
        linarith
    have hφab := hmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
    simp only [hφ, intervalIntegral.integral_same, sub_zero] at hφab
    have hnn : 0 ≤ ∫ s in a..b, A s :=
      intervalIntegral.integral_nonneg hab fun x hx => (hpos x hx).le
    rw [abs_of_nonneg hnn]
    calc ∫ s in a..b, A s ≤ C * (L b - L a) := by linarith
      _ ≤ C * |L b - L a| := mul_le_mul_of_nonneg_left (le_abs_self _) hC0
  · set φ : ℝ → ℝ := fun u => (∫ s in a..u, A s) - C * L u with hφ
    have hmono : MonotoneOn φ (Icc a b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
        (hintc.continuousOn.sub (hLc.const_smul C)) (f' := fun x => A x - C * deriv L x) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact ((hint x).sub ((hpt x hx).1.const_mul C)).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have := ((hpt x hx).2.2 (hneg x (Ioo_subset_Icc_self hx))).2
        linarith
    have hφab := hmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
    simp only [hφ, intervalIntegral.integral_same, zero_sub] at hφab
    have hnp : ∫ s in a..b, A s ≤ 0 := by
      have h := intervalIntegral.integral_nonneg (μ := volume) (f := fun s => -A s) hab
        fun x hx => (neg_pos.2 (hneg x hx)).le
      rw [intervalIntegral.integral_neg] at h
      linarith
    rw [abs_of_nonpos hnp]
    calc -∫ s in a..b, A s ≤ C * (L a - L b) := by linarith
      _ ≤ C * |L b - L a| := by
        rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self _) hC0


/-- Sign algebra of the pointwise identity `A · e^{I} = 2π ℓ P`. -/
theorem gblae_sign (At ℓ P Mx I1 T Md : ℝ) (hPpos : 0 < P) (hPle : P ≤ Mx)
    (hI1lb : -(T * Md) ≤ I1) (hkey : At * Real.exp I1 = 2 * π * ℓ * P) :
    (0 < At → 0 < ℓ ∧ At ≤ 2 * π * Mx * Real.exp (T * Md) * ℓ) ∧
      (At < 0 → ℓ < 0 ∧ 2 * π * Mx * Real.exp (T * Md) * ℓ ≤ At) := by
  have hMx0 : 0 ≤ Mx := hPpos.le.trans hPle
  have hE1pos : 0 < Real.exp I1 := Real.exp_pos _
  have hE1lb : Real.exp (-(T * Md)) ≤ Real.exp I1 := Real.exp_le_exp.2 hI1lb
  have hinvE : 1 / Real.exp I1 ≤ Real.exp (T * Md) := by
    rw [div_le_iff₀ hE1pos, ← Real.exp_add]
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (T * Md + I1) := Real.exp_le_exp.2 (by linarith only [hI1lb])
  have hAform : At = 2 * π * ℓ * P * (1 / Real.exp I1) := by
    field_simp; linarith only [hkey]
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · have hℓpos : 0 < ℓ := by
      by_contra h
      push_neg at h
      have : 2 * π * ℓ * P ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
          hPpos.le
      nlinarith
    refine ⟨hℓpos, ?_⟩
    rw [hAform]
    have h1 : 0 ≤ 2 * π * ℓ := by positivity
    have h2 : 2 * π * ℓ * P ≤ 2 * π * ℓ * Mx := mul_le_mul_of_nonneg_left hPle h1
    have h3 : 0 ≤ 1 / Real.exp I1 := by positivity
    calc 2 * π * ℓ * P * (1 / Real.exp I1) ≤ 2 * π * ℓ * Mx * Real.exp (T * Md) :=
          mul_le_mul h2 hinvE h3 (by positivity)
      _ = 2 * π * Mx * Real.exp (T * Md) * ℓ := by ring
  · have hℓneg : ℓ < 0 := by
      by_contra h
      push_neg at h
      have : 0 ≤ 2 * π * ℓ * P := by positivity
      nlinarith
    refine ⟨hℓneg, ?_⟩
    rw [hAform]
    have h1 : 0 ≤ -(2 * π * ℓ) := by nlinarith [Real.pi_pos]
    have h2 : -(2 * π * ℓ) * P ≤ -(2 * π * ℓ) * Mx := mul_le_mul_of_nonneg_left hPle h1
    have h3 : 0 ≤ 1 / Real.exp I1 := by positivity
    have h4 : -(2 * π * ℓ) * P * (1 / Real.exp I1) ≤ -(2 * π * ℓ) * Mx * Real.exp (T * Md) :=
      mul_le_mul h2 hinvE h3 (by positivity)
    nlinarith

theorem abs_integral_liouville_le_mul_leafAngle_aux (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (z₀ : ℂ)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hV : charField e z₀ = 0) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (E : ℂ → ℂ) (hE₁ : ∀ z ∈ sphere (0 : ℂ) 1, E z = z)
    (hEL : ∀ p q : ℂ, p ∈ closedBall (0 : ℂ) 1 → p ≠ z₀ → SameLeaf e p q → E p = E q)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K) :
    ∃ C : ℝ, ∀ (c : ℝ → ℂ) (L : ℝ → ℝ) (a b : ℝ), a ≤ b → ContDiff ℝ 1 c →
      (∀ t ∈ Icc a b, c t ∈ K) →
      (∀ t ∈ Icc a b, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t)) ≠ 0) →
      ContinuousOn L (Icc a b) → (∀ t ∈ Icc a b, E (c t) = ccwLoop 1 (L t)) →
      |∫ t in a..b, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t))| ≤ C * |L b - L a| := by
  -- the action density in terms of the characteristic field
  have hliou_add : ∀ (x v w : V 1), liouville x (v + w) = liouville x v + liouville x w := by
    intro x v w
    simp only [liouville, omega0, dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  have hliou_smul : ∀ (x v : V 1) (r : ℝ), liouville x (r • v) = r * liouville x v := by
    intro x v r
    simp only [liouville, omega0, dot, Pi.smul_apply, smul_eq_mul]
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hα : ∀ z w : ℂ, liouville (e z) (fderiv ℝ e z w) =
      (charField e z).re * w.im - (charField e z).im * w.re := by
    intro z w
    have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, hliou_add, hliou_smul, hliou_smul]
    simp only [charField, ds, dt]
    ring
  -- the cut-off characteristic field and its flow
  let χ : ContDiffBump (0 : ℂ) := ⟨2, 3, by norm_num, by norm_num⟩
  set X : ℂ → ℂ := fun z => ((χ z : ℝ) : ℂ) * charField e z with hXdef
  have hVc := contDiff_charField e he
  have hX : ContDiff ℝ ∞ X := (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul hVc
  have hXK : HasCompactSupport X := by
    have : HasCompactSupport (fun z => ((χ z : ℝ) : ℂ)) :=
      χ.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
    exact this.mul_right
  have hXV : ∀ z ∈ ball (0 : ℂ) 2, X z = charField e z := by
    intro z hz
    have : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp [hXdef, this]
  have hXV1 : ∀ z ∈ closedBall (0 : ℂ) 1, X z = charField e z := fun z hz =>
    hXV z (closedBall_subset_ball (by norm_num) hz)
  obtain ⟨ψ, hψc, -, hψ0, -, hψd⟩ := FlowCalculus.exists_continuous_bijective_complete_flow
    (fun _ y => X y) (hX.comp contDiff_snd)
    ⟨tsupport X, hXK, fun _ y hy => image_eq_zero_of_notMem_tsupport hy⟩
  have hψd' : ∀ t y, HasDerivAt (fun s => ψ s y) (X (ψ t y)) t := hψd
  have hψ : ContDiff ℝ ∞ (fun p : ℝ × ℂ => ψ p.1 p.2) :=
    FlowCalculus.contDiff_complete_solution_family (fun _ y => X y) ψ (hX.comp contDiff_snd)
      hψc hψ0 hψd
  clear hψd
  have hψd := hψd'
  obtain ⟨bx, hbc, hb⟩ := exists_exitTime_of_leavesRadiateFrom e he z₀ hz₀ hV hL hS X hX hXK hXV ψ
    hψc hψ0 hψd
  set D := closedBall (0 : ℂ) 1 \ {z₀} with hD
  have hKD : K ⊆ D := fun z hz => ⟨hK₁ hz, fun h => hK₀ (by rw [mem_singleton_iff] at h; rwa [← h])⟩
  -- E is the exit point of the leaf
  have hEx : ∀ z ∈ D, E z = ψ (bx z) z := by
    intro z hz
    obtain ⟨hb0, hin, hsph, -⟩ := hb z hz.1 hz.2
    have hmem : ∀ r ∈ uIcc 0 (bx z), ψ r z ∈ closedBall (0 : ℂ) 1 := by
      intro r hr
      rw [uIcc_of_le hb0] at hr
      rcases hr.2.lt_or_eq with h | h
      · exact ball_subset_closedBall (hin r h)
      · rw [h]; exact sphere_subset_closedBall hsph
    have hsl : SameLeaf e z (ψ (bx z) z) := by
      refine ⟨fun r => ψ r z, 0, bx z, hψ0 z, rfl, fun r hr => ⟨hmem r hr, ?_⟩⟩
      have := (hψd r z).hasDerivWithinAt (s := uIcc 0 (bx z))
      rwa [hXV1 _ (hmem r hr)] at this
    rw [hEL z _ hz.1 hz.2 hsl, hE₁ _ hsph]
  -- constants
  set dv : ℂ → ℝ := fun z => (fderiv ℝ X z 1).re + (fderiv ℝ X z Complex.I).im with hdv
  have hfdc : Continuous (fderiv ℝ X) := hX.continuous_fderiv (by simp)
  have hdvc : Continuous dv := by
    simp only [hdv]
    exact (Complex.continuous_re.comp (hfdc.clm_apply continuous_const)).add
      (Complex.continuous_im.comp (hfdc.clm_apply continuous_const))
  have hdvK : HasCompactSupport dv := by
    have h := hXK.fderiv (𝕜 := ℝ)
    refine h.mono' ?_
    intro z hz
    by_contra hzn
    apply hz
    have : fderiv ℝ X z = 0 := image_eq_zero_of_notMem_tsupport hzn
    simp [hdv, this]
  obtain ⟨Mx, hMx⟩ := hX.continuous.bounded_above_of_compact_support hXK
  obtain ⟨Md, hMd⟩ := hdvc.bounded_above_of_compact_support hdvK
  have hMx0 : 0 ≤ Mx := (norm_nonneg _).trans (hMx 0)
  have hMd0 : 0 ≤ Md := (norm_nonneg _).trans (hMd 0)
  obtain ⟨T, hT⟩ := hK.bddAbove_image (hbc.mono hKD)
  have hTb : ∀ z ∈ K, bx z ≤ T := fun z hz => hT ⟨z, hz, rfl⟩
  set C : ℝ := 2 * π * Mx * Real.exp (T * Md) with hCdef
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, ?_⟩
  intro c L a b hab hc hcK hcα hLc hEL'
  set A : ℝ → ℝ := fun t => liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t)) with hAdef
  have hA_eq : A = fun t => (charField e (c t)).re * (deriv c t).im -
      (charField e (c t)).im * (deriv c t).re := funext fun t => hα _ _
  have hcd : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hAc : Continuous A := by
    rw [hA_eq]
    have h1 : Continuous fun t => charField e (c t) := hVc.continuous.comp hc.continuous
    exact ((Complex.continuous_re.comp h1).mul (Complex.continuous_im.comp hcd)).sub
      ((Complex.continuous_im.comp h1).mul (Complex.continuous_re.comp hcd))
  -- pointwise comparison at interior points
  have hpt : ∀ t ∈ Ioo a b, HasDerivAt L (deriv L t) t ∧
      (0 < A t → 0 < deriv L t ∧ A t ≤ C * deriv L t) ∧
      (A t < 0 → deriv L t < 0 ∧ C * deriv L t ≤ A t) := by
    intro t ht
    have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hnhds : Ioo a b ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    set y := c t with hy
    have hyD : y ∈ D := hKD (hcK t htI)
    set τ : ℝ → ℝ := fun s => bx (c s) with hτdef
    have hτc : ContinuousAt τ t := by
      have : ContinuousOn τ (Ioo a b) :=
        hbc.comp hc.continuous.continuousOn fun s hs => hKD (hcK s (Ioo_subset_Icc_self hs))
      exact this.continuousAt hnhds
    obtain ⟨hb0, -, hsph, -⟩ := hb y hyD.1 hyD.2
    -- the exit time is differentiable
    set f : ℝ × ℝ → ℝ := fun p => ‖ψ p.2 (c p.1)‖ ^ 2 with hfdef
    have hψ1 : ContDiff ℝ 1 (fun p : ℝ × ℂ => ψ p.1 p.2) := hψ.of_le (by simp)
    have hfC : ContDiff ℝ 1 f :=
      (contDiff_norm_sq ℝ).comp (hψ1.comp (contDiff_snd.prodMk (hc.comp contDiff_fst)))
    have hfd : DifferentiableAt ℝ f (t, τ t) := hfC.differentiable (by simp) _
    set G : ℝ → ℂ := fun s => ψ (τ s) (c s) with hGdef
    have hGt : G t = ψ (bx y) y := rfl
    have hGs : G t ∈ sphere (0 : ℂ) 1 := hsph
    set P : ℝ := (X (G t)).re * (G t).re + (X (G t)).im * (G t).im with hPdef
    have hPpos : 0 < P := by
      have h := hS _ hGs
      rw [hα, ← hXV1 _ (sphere_subset_closedBall hGs)] at h
      simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im] at h
      simp only [hPdef]; linarith only [h]
    have hPle : P ≤ Mx := by
      have h1 : P = (X (G t) * (starRingEnd ℂ) (G t)).re := by
        simp [hPdef, Complex.mul_re]
      have h2 : ‖G t‖ = 1 := by simpa using hGs
      rw [h1]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj, h2, mul_one]
      exact hMx _
    have hd1 : HasDerivAt (fun s => f (t, s)) (2 * inner ℝ (G t) (X (G t))) (τ t) := by
      have := (hψd (τ t) y).norm_sq
      simpa [hfdef] using this
    have hinv : ((fderiv ℝ f (t, τ t)).comp
        (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
      have hval : ((fderiv ℝ f (t, τ t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) 1 =
          2 * inner ℝ (G t) (X (G t)) := by
        have h2 : HasDerivAt (fun s : ℝ => f (t, s))
            ((fderiv ℝ f (t, τ t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ) 1) (τ t) := by
          have h3 : HasDerivAt (fun s : ℝ => (t, s)) ((0 : ℝ), (1 : ℝ)) (τ t) :=
            (hasDerivAt_const _ t).prodMk (hasDerivAt_id _)
          exact hfd.hasFDerivAt.comp_hasDerivAt (τ t) h3
        exact h2.unique hd1
      have hne : 2 * inner ℝ (G t) (X (G t)) ≠ 0 := by
        have : inner ℝ (G t) (X (G t)) = P := by
          simp [hPdef, Complex.inner, Complex.mul_re]
        rw [this]; positivity
      refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne), ?_⟩
      apply ContinuousLinearMap.ext_ring
      simp [hval]
    have heq : ∀ᶠ x in 𝓝 t, f (x, τ x) = f (t, τ t) := by
      filter_upwards [hnhds] with x hx
      have hxD : c x ∈ D := hKD (hcK x (Ioo_subset_Icc_self hx))
      obtain ⟨-, -, hsx, -⟩ := hb (c x) hxD.1 hxD.2
      have h1 : ‖ψ (bx (c x)) (c x)‖ = 1 := by simpa using hsx
      have h2 : ‖ψ (bx y) y‖ = 1 := by simpa using hsph
      show ‖ψ (bx (c x)) (c x)‖ ^ 2 = ‖ψ (bx y) y‖ ^ 2
      rw [h1, h2]
    have hτC : ContDiffAt ℝ 1 τ t :=
      ImplicitCalculus.contDiffAt_continuous_solution 1 (by simp) f τ t (hfC.contDiffAt) hτc hinv heq
    have hτd : HasDerivAt τ (deriv τ t) t :=
      (hτC.differentiableAt (by simp)).hasDerivAt
    -- derivative of the exit point
    have hΨd : Differentiable ℝ (fun p : ℝ × ℂ => ψ p.1 p.2) := hψ.differentiable (by simp)
    have hfst : fderiv ℝ (fun p : ℝ × ℂ => ψ p.1 p.2) (τ t, y) (1, 0) = X (G t) := by
      have h1 : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℂ)) (τ t) :=
        (hasDerivAt_id _).prodMk (hasDerivAt_const _ y)
      have h2 := (hΨd (τ t, y)).hasFDerivAt.comp_hasDerivAt (τ t) h1
      simp only [Function.comp_def] at h2
      exact h2.unique (hψd (τ t) y)
    have hsnd : ∀ v, fderiv ℝ (ψ (τ t)) y v =
        fderiv ℝ (fun p : ℝ × ℂ => ψ p.1 p.2) (τ t, y) (0, v) := by
      intro v
      have h : HasFDerivAt (fun z => ψ (τ t) z)
          ((fderiv ℝ (fun p : ℝ × ℂ => ψ p.1 p.2) (τ t, y)).comp
            (ContinuousLinearMap.inr ℝ ℝ ℂ)) y :=
        (hΨd (τ t, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (τ t) y)
      rw [h.fderiv]; rfl
    set w := deriv c t with hw
    have hcdt : HasDerivAt c w t := (hc.differentiable (by simp) t).hasDerivAt
    have hGd : HasDerivAt G (deriv τ t • X (G t) + fderiv ℝ (ψ (τ t)) y w) t := by
      have h1 : HasDerivAt (fun s => (τ s, c s)) (deriv τ t, w) t := hτd.prodMk hcdt
      have h2 := (hΨd (τ t, y)).hasFDerivAt.comp_hasDerivAt t h1
      simp only [Function.comp_def] at h2
      refine h2.congr_deriv ?_
      have hsplit : ((deriv τ t, w) : ℝ × ℂ) = deriv τ t • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), w) := by
        ext <;> simp
      have hlin := (fderiv ℝ (fun p : ℝ × ℂ => ψ p.1 p.2) (τ t, y)).map_add
        (deriv τ t • ((1 : ℝ), (0 : ℂ))) ((0 : ℝ), w)
      rw [ContinuousLinearMap.map_smul, hfst, ← hsnd] at hlin
      rw [hsplit]
      exact hlin
    -- the angle is differentiable
    have hLca : ContinuousAt L t := hLc.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hGL : (fun s => ccwLoop 1 (L s)) =ᶠ[𝓝 t] G := by
      filter_upwards [hnhds] with s hs
      have hsI := Ioo_subset_Icc_self hs
      rw [← hEL' s hsI, hEx _ (hKD (hcK s hsI))]
    have hLdiff : DifferentiableAt ℝ L t :=
      differentiableAt_of_differentiableAt_ccwLoop_comp hLca
        (hGd.differentiableAt.congr_of_eventuallyEq hGL)
    have hLd : HasDerivAt L (deriv L t) t := hLdiff.hasDerivAt
    set ℓ := deriv L t with hℓ
    have hcw : HasDerivAt (fun s => ccwLoop 1 (L s))
        (ccwLoop 1 (L t) * (((2 * π * ℓ : ℝ) : ℂ) * Complex.I)) t := by
      have h1 : HasDerivAt (fun s => ((2 * π * L s : ℝ) : ℂ) * Complex.I)
          (((2 * π * ℓ : ℝ) : ℂ) * Complex.I) t :=
        ((hLd.const_mul (2 * π)).ofReal_comp).mul_const Complex.I
      have h2 := h1.cexp
      simp only [ccwLoop, Complex.ofReal_one, one_mul]
      exact h2
    have hGt' : G t = ccwLoop 1 (L t) := by
      rw [← hEL' t htI, hEx _ hyD]
    have hG' : deriv τ t • X (G t) + fderiv ℝ (ψ (τ t)) y w =
        G t * (((2 * π * ℓ : ℝ) : ℂ) * Complex.I) := by
      have h := hGd.unique (hcw.congr_of_eventuallyEq hGL.symm)
      rw [h, hGt']
    -- transport of the action density along the flow
    set W : ℝ → ℝ := fun s => (X (ψ s y)).re * (fderiv ℝ (ψ s) y w).im -
      (X (ψ s y)).im * (fderiv ℝ (ψ s) y w).re with hWdef
    have hWd : ∀ s, HasDerivAt W (dv (ψ s y) * W s) s := fun s =>
      hasDerivAt_wedge_flow X hX ψ hψ hψd s y w
    have hdvs : Continuous fun s => dv (ψ s y) :=
      hdvc.comp (hψc.comp (continuous_id.prodMk continuous_const))
    have hWτ := eq_mul_exp_integral_of_hasDerivAt_mul hWd hdvs (τ t)
    have hW0 : W 0 = A t := by
      have hid : ψ 0 = id := funext hψ0
      have h0 : fderiv ℝ (ψ 0) y = ContinuousLinearMap.id ℝ ℂ := by rw [hid]; exact fderiv_id
      have hψ0y : ψ 0 y = y := hψ0 y
      simp only [hWdef, h0, hψ0y, ContinuousLinearMap.id_apply]
      rw [hXV1 y hyD.1]
      exact (hα _ _).symm
    have hWτ' : W (τ t) = 2 * π * ℓ * P := by
      have hD' : fderiv ℝ (ψ (τ t)) y w =
          G t * (((2 * π * ℓ : ℝ) : ℂ) * Complex.I) - deriv τ t • X (G t) := by
        rw [← hG']; ring
      simp only [hWdef]
      rw [show ψ (τ t) y = G t from rfl, hD']
      simp only [hPdef, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.real_smul]
      ring
    set I1 := ∫ s in (0 : ℝ)..τ t, dv (ψ s y) with hI1
    have hI1lb : -(T * Md) ≤ I1 := by
      have hn : ‖I1‖ ≤ Md * |τ t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => hMd _
      have hτT : τ t ≤ T := hTb y (hcK t htI)
      rw [sub_zero, abs_of_nonneg hb0] at hn
      have h4 := neg_abs_le I1
      rw [Real.norm_eq_abs] at hn
      have h3 : Md * τ t ≤ Md * T := mul_le_mul_of_nonneg_left hτT hMd0
      have h5 : T * Md = Md * T := mul_comm _ _
      linarith only [hn, h3, h4, h5]
    have hkey : A t * Real.exp I1 = 2 * π * ℓ * P := by
      rw [← hW0, ← hWτ', hWτ]
    exact ⟨hLd, gblae_sign (A t) ℓ P Mx I1 T Md hPpos hPle hI1lb hkey⟩
  exact gblae_final A L a b C hab hC0 hAc hLc hcα hpt

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set
open scoped ContDiff Real

theorem solution (e : ℂ → V 1) (he : ContDiff ℝ ∞ e) (z₀ : ℂ)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hV : charField e z₀ = 0) (hL : LeavesRadiateFrom e z₀)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, 0 < liouville (e z) (fderiv ℝ e z (Complex.I * z)))
    (E : ℂ → ℂ) (hE₁ : ∀ z ∈ sphere (0 : ℂ) 1, E z = z)
    (hEL : ∀ p q : ℂ, p ∈ closedBall (0 : ℂ) 1 → p ≠ z₀ → SameLeaf e p q → E p = E q)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K) :
    ∃ C : ℝ, ∀ (c : ℝ → ℂ) (L : ℝ → ℝ) (a b : ℝ), a ≤ b → ContDiff ℝ 1 c →
      (∀ t ∈ Icc a b, c t ∈ K) →
      (∀ t ∈ Icc a b, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t)) ≠ 0) →
      ContinuousOn L (Icc a b) → (∀ t ∈ Icc a b, E (c t) = ccwLoop 1 (L t)) →
      |∫ t in a..b, liouville (e (c t)) (fderiv ℝ e (c t) (deriv c t))| ≤ C * |L b - L a| :=
  abs_integral_liouville_le_mul_leafAngle_aux e he z₀ hz₀ hV hL hS E hE₁ hEL K hK hK₁ hK₀
