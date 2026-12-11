-- Prove2me | solution 1 for FiniteEnergyPlane.integral_omega0_polarSector_eq
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T16:18:18.586173+00:00
-- url     : https://prove2.me/submissions/031b5b08-a525-499d-8684-883c913b0deb

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib
import Theorems.hex_ec.hex_6d.Thm_FiniteEnergyPlane_integral_mul_integral_bilin_annularSector_eq
import Theorems.hex_39.hex_27.Thm_FiniteEnergyPlane_integral_image_circleMap_sector_eq
import Theorems.hex_a3.hex_5a.Thm_FiniteEnergyPlane_omega0_antisymm



namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Real Interval

theorem gbflx_j0_add {n : ℕ} (u v : V n) : j0 (u + v) = j0 u + j0 v := by
  funext k; simp only [j0, Pi.add_apply]; split_ifs <;> ring

theorem gbflx_j0_smul {n : ℕ} (c : ℝ) (u : V n) : j0 (c • u) = c • j0 u := by
  funext k; simp only [j0, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- `j0` as a continuous linear map. -/
noncomputable def gbflxJ0L {n : ℕ} : V n →L[ℝ] V n :=
  LinearMap.toContinuousLinearMap
    { toFun := j0, map_add' := gbflx_j0_add, map_smul' := gbflx_j0_smul }

/-- `ω₀` as a continuous bilinear map. -/
noncomputable def gbflxOmegaL {n : ℕ} : V n →L[ℝ] V n →L[ℝ] ℝ :=
  ∑ k, ((ContinuousLinearMap.proj k).comp gbflxJ0L).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * (n + 1)) => ℝ) k)

theorem gbflxOmegaL_apply {n : ℕ} (u v : V n) : gbflxOmegaL u v = omega0 u v := by
  simp [gbflxOmegaL, gbflxJ0L, omega0, dot, ContinuousLinearMap.sum_apply]

theorem gbflx_ccwLoop_eq (ρ t : ℝ) : ccwLoop ρ t = circleMap 0 ρ (2 * π * t) := by
  simp [ccwLoop, circleMap]

theorem gbflx_hasDerivAt_ccwLoop_t (R t : ℝ) :
    HasDerivAt (fun t => ccwLoop R t) ((2 * π : ℝ) • (circleMap 0 R (2 * π * t) * Complex.I)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have h2 := (hasDerivAt_circleMap 0 R (2 * π * t)).scomp t h1
  simp only [Function.comp_def] at h2
  have h3 : (fun t => ccwLoop R t) = fun x => circleMap 0 R (2 * π * x) :=
    funext fun s => gbflx_ccwLoop_eq R s
  rw [h3]; exact h2

theorem gbflx_hasDerivAt_ccwLoop_r (ρ θ : ℝ) :
    HasDerivAt (fun s => ccwLoop s θ) (circleMap 0 1 (2 * π * θ)) ρ := by
  have : HasDerivAt (fun s : ℝ => (s : ℂ) * circleMap 0 1 (2 * π * θ))
      ((1 : ℝ) * circleMap 0 1 (2 * π * θ)) ρ :=
    ((hasDerivAt_id ρ).ofReal_comp).mul_const _
  convert this using 1
  · funext s; rw [gbflx_ccwLoop_eq]; simp [circleMap]
  · simp

theorem integral_omega0_polarSector_eq_aux {n : ℕ} (W : ℂ → V n)
    (hW : ContDiffOn ℝ 2 W (closedBall 0 1)) (r₁ θ₁ θ₂ : ℝ) (hr₁ : 0 < r₁) (hr₁₁ : r₁ < 1)
    (hθ : θ₁ < θ₂) (hθ₁ : θ₂ ≤ θ₁ + 1) :
    ∫ z in (fun p : ℝ × ℝ => ccwLoop p.1 p.2) '' (Ioo r₁ 1 ×ˢ Ioo θ₁ θ₂),
        omega0 (ds W z) (dt W z) =
      (∫ θ in θ₁..θ₂, liouville (W (ccwLoop 1 θ)) (deriv (fun t => W (ccwLoop 1 t)) θ)) -
        (∫ θ in θ₁..θ₂, liouville (W (ccwLoop r₁ θ)) (deriv (fun t => W (ccwLoop r₁ t)) θ)) -
        (∫ ρ in r₁..1, liouville (W (ccwLoop ρ θ₂)) (deriv (fun s => W (ccwLoop s θ₂)) ρ)) +
        (∫ ρ in r₁..1, liouville (W (ccwLoop ρ θ₁)) (deriv (fun s => W (ccwLoop s θ₁)) ρ)) := by
  set D := closedBall (0 : ℂ) 1 with hD
  set Du := fderivWithin ℝ W D with hDudef
  set σ : V n →L[ℝ] V n →L[ℝ] ℝ := gbflxOmegaL with hσdef
  have hσ : ∀ x y, σ x y = -σ y x := fun x y => by
    simp only [hσdef, gbflxOmegaL_apply]; exact omega0_antisymm x y
  have hDU : UniqueDiffOn ℝ D :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
  have hDc : ContinuousOn Du D := hW.continuousOn_fderivWithin hDU (by simp)
  have hfd : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ W z = Du z := fun z hz =>
    (fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)).symm
  have hWd : ∀ z ∈ D, HasFDerivWithinAt W (Du z) D z := fun z hz =>
    ((hW.differentiableOn (by simp)) z hz).hasFDerivWithinAt
  have hWa : ∀ z ∈ ball (0 : ℂ) 1, HasFDerivAt W (Du z) z := fun z hz =>
    (hWd z (ball_subset_closedBall hz)).hasFDerivAt
      (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set α := 2 * π * θ₁ with hα
  set β := 2 * π * θ₂ with hβ
  have hαβ : α ≤ β := (mul_lt_mul_of_pos_left hθ h2π).le
  have hβα : β ≤ α + 2 * π := by
    have := mul_le_mul_of_nonneg_left hθ₁ h2π.le
    rw [hα, hβ]; linarith
  -- the sector in `circleMap` coordinates
  have himg : (fun p : ℝ × ℝ => ccwLoop p.1 p.2) '' (Ioo r₁ 1 ×ˢ Ioo θ₁ θ₂) =
      (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) '' (Ioo r₁ 1 ×ˢ Ioo α β) := by
    ext z
    constructor
    · rintro ⟨⟨ρ, t⟩, ⟨hρ, ht⟩, rfl⟩
      refine ⟨(ρ, 2 * π * t), ⟨hρ, ?_, ?_⟩, (gbflx_ccwLoop_eq ρ t).symm⟩
      · exact mul_lt_mul_of_pos_left ht.1 h2π
      · exact mul_lt_mul_of_pos_left ht.2 h2π
    · rintro ⟨⟨ρ, φ⟩, ⟨hρ, hφ⟩, rfl⟩
      refine ⟨(ρ, φ / (2 * π)), ⟨hρ, ?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ h2π]; linarith [hφ.1]
      · rw [div_lt_iff₀ h2π]; linarith [hφ.2]
      · show ccwLoop ρ (φ / (2 * π)) = circleMap 0 ρ φ
        rw [gbflx_ccwLoop_eq]; congr 1; field_simp
  rw [himg, integral_image_circleMap_sector_eq _ hr₁.le hβα]
  -- the integrand on the parameter rectangle
  set H : ℝ × ℝ → ℝ := fun p =>
    p.1 * σ (Du (circleMap 0 p.1 p.2) 1) (Du (circleMap 0 p.1 p.2) Complex.I) with hH
  have hmemD : ∀ p : ℝ × ℝ, p.1 ∈ Icc r₁ 1 → circleMap 0 p.1 p.2 ∈ D := fun p hp => by
    rw [hD, mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos (by linarith [hp.1])]
    exact hp.2
  have hmemB : ∀ p : ℝ × ℝ, p.1 ∈ Ioo r₁ 1 → circleMap 0 p.1 p.2 ∈ ball (0 : ℂ) 1 :=
    fun p hp => by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos (by linarith [hp.1])]
      exact hp.2
  have hcongr : ∫ p in Ioo r₁ 1 ×ˢ Ioo α β, p.1 • omega0 (ds W (circleMap 0 p.1 p.2))
      (dt W (circleMap 0 p.1 p.2)) = ∫ p in Ioo r₁ 1 ×ˢ Ioo α β, H p := by
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
    have hz := hmemB p hp.1
    simp only [hH, hσdef, gbflxOmegaL_apply, ds, dt, smul_eq_mul, hfd _ hz]
  rw [hcongr]
  have hPc : Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) := by
    unfold circleMap; fun_prop
  have hHc : ContinuousOn H (Icc r₁ 1 ×ˢ Icc α β) := by
    have hcD : ContinuousOn (fun p : ℝ × ℝ => Du (circleMap 0 p.1 p.2)) (Icc r₁ 1 ×ˢ Icc α β) :=
      hDc.comp hPc.continuousOn fun p hp => hmemD p hp.1
    exact continuousOn_fst.mul ((σ.continuous.comp_continuousOn
      (hcD.clm_apply continuousOn_const)).clm_apply (hcD.clm_apply continuousOn_const))
  have hHi : IntegrableOn H (Ioo r₁ 1 ×ˢ Ioo α β) :=
    (hHc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hprod : ∫ p in Ioo r₁ 1 ×ˢ Ioo α β, H p = ∫ x in Ioo r₁ 1, ∫ y in Ioo α β, H (x, y) :=
    setIntegral_prod H hHi
  rw [hprod]
  have hfub : ∫ x in Ioo r₁ 1, ∫ y in Ioo α β, H (x, y) =
      ∫ r in r₁..1, r * ∫ θ in α..β, σ (Du (circleMap 0 r θ) 1) (Du (circleMap 0 r θ) Complex.I) := by
    rw [intervalIntegral.integral_of_le hr₁₁.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
    simp only [hH]
    rw [intervalIntegral.integral_of_le hαβ, integral_Ioc_eq_integral_Ioo, integral_const_mul]
  rw [hfub]
  have hann : ∀ z : ℂ, z ∈ {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} → z ∈ D := fun z hz => by
    rw [hD, mem_closedBall_zero_iff]; exact hz.2
  rw [integral_mul_integral_bilin_annularSector_eq σ hσ hr₁ hr₁₁.le hαβ
    (hW.mono fun z hz => hann z ⟨hz.1.le, hz.2.le⟩)
    (fun z h1 h2 => hfd z (mem_ball_zero_iff.mpr h2))
    (hW.continuousOn.mono hann) (hDc.mono hann) 0]
  -- the arcs
  have harc : ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∫ θ in θ₁..θ₂, liouville (W (ccwLoop R θ)) (deriv (fun t => W (ccwLoop R t)) θ) =
        (1 / 2) * ∫ φ in α..β, σ (W (circleMap 0 R φ) - 0)
          (Du (circleMap 0 R φ) (circleMap 0 R φ * Complex.I)) := by
    intro R hR hR1
    set g : ℝ → ℝ := fun φ => σ (W (circleMap 0 R φ) - 0)
      (Du (circleMap 0 R φ) (circleMap 0 R φ * Complex.I)) with hg
    have hpt : ∀ θ : ℝ, liouville (W (ccwLoop R θ)) (deriv (fun t => W (ccwLoop R t)) θ) =
        π * g (2 * π * θ) := by
      intro θ
      have hz : circleMap 0 R (2 * π * θ) ∈ D := by
        rw [hD, mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hR]; exact hR1
      have hmaps : MapsTo (fun t => ccwLoop R t) univ D := fun t _ => by
        show ccwLoop R t ∈ D
        rw [gbflx_ccwLoop_eq, hD, mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hR]
        exact hR1
      have hd := (hWd (ccwLoop R θ) (by rw [gbflx_ccwLoop_eq]; exact hz)).comp_hasDerivWithinAt θ
        ((gbflx_hasDerivAt_ccwLoop_t R θ).hasDerivWithinAt (s := univ)) hmaps
      rw [hasDerivWithinAt_univ] at hd
      have hder : deriv (fun t => W (ccwLoop R t)) θ =
          Du (ccwLoop R θ) ((2 * π : ℝ) • (circleMap 0 R (2 * π * θ) * Complex.I)) := hd.deriv
      rw [hder, liouville, gbflx_ccwLoop_eq, map_smul, ← gbflxOmegaL_apply, ← hσdef]
      simp only [hg, sub_zero, map_smul, smul_eq_mul]
      ring
    simp only [hpt]
    have hπ' : π * (2 * π)⁻¹ = 1 / 2 := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ Real.pi_pos.ne', mul_one, one_div]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left g h2π.ne',
      smul_eq_mul, ← mul_assoc, hπ']
  -- the radial sides
  have hside : ∀ θ : ℝ,
      ∫ ρ in r₁..1, liouville (W (ccwLoop ρ θ)) (deriv (fun s => W (ccwLoop s θ)) ρ) =
        (1 / 2) * ∫ r in r₁..1, σ (W (circleMap 0 r (2 * π * θ)) - 0)
          (Du (circleMap 0 r (2 * π * θ)) (circleMap 0 1 (2 * π * θ))) := by
    intro θ
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with ρ hρ1 hρ
    rw [uIoc_of_le hr₁₁.le] at hρ
    have hρI : ρ ∈ Ioo r₁ 1 := ⟨hρ.1, lt_of_le_of_ne hρ.2 hρ1⟩
    have hz := hmemB (ρ, 2 * π * θ) hρI
    have hd := (hWa (ccwLoop ρ θ) (by rw [gbflx_ccwLoop_eq]; exact hz)).comp_hasDerivAt ρ
      (gbflx_hasDerivAt_ccwLoop_r ρ θ)
    have hder : deriv (fun s => W (ccwLoop s θ)) ρ =
        Du (ccwLoop ρ θ) (circleMap 0 1 (2 * π * θ)) := hd.deriv
    rw [hder, liouville, gbflx_ccwLoop_eq, ← gbflxOmegaL_apply, ← hσdef, sub_zero]
    ring
  rw [harc 1 one_pos le_rfl, harc r₁ hr₁ hr₁₁.le, hside θ₁, hside θ₂]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set
open scoped ContDiff Real

theorem solution {n : ℕ} (W : ℂ → V n)
    (hW : ContDiffOn ℝ 2 W (closedBall 0 1)) (r₁ θ₁ θ₂ : ℝ) (hr₁ : 0 < r₁) (hr₁₁ : r₁ < 1)
    (hθ : θ₁ < θ₂) (hθ₁ : θ₂ ≤ θ₁ + 1) :
    ∫ z in (fun p : ℝ × ℝ => ccwLoop p.1 p.2) '' (Ioo r₁ 1 ×ˢ Ioo θ₁ θ₂),
        omega0 (ds W z) (dt W z) =
      (∫ θ in θ₁..θ₂, liouville (W (ccwLoop 1 θ)) (deriv (fun t => W (ccwLoop 1 t)) θ)) -
        (∫ θ in θ₁..θ₂, liouville (W (ccwLoop r₁ θ)) (deriv (fun t => W (ccwLoop r₁ t)) θ)) -
        (∫ ρ in r₁..1, liouville (W (ccwLoop ρ θ₂)) (deriv (fun s => W (ccwLoop s θ₂)) ρ)) +
        (∫ ρ in r₁..1, liouville (W (ccwLoop ρ θ₁)) (deriv (fun s => W (ccwLoop s θ₁)) ρ)) :=
  integral_omega0_polarSector_eq_aux W hW r₁ θ₁ θ₂ hr₁ hr₁₁ hθ hθ₁
