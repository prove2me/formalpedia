-- Prove2me | solution 1 for FiniteEnergyPlane.integral_mul_integral_bilin_annularSector_eq
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T16:03:20.387197+00:00
-- url     : https://prove2.me/submissions/bc139252-2f99-431b-bc61-af6be6255115

import Mathlib



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real Interval

set_option maxHeartbeats 2000000 in
/-- Green's formula in polar coordinates on an annular sector, for the pull-back of an antisymmetric
bilinear form. -/
theorem integral_mul_integral_bilin_annularSector_eq_aux {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (σ : F →L[ℝ] F →L[ℝ] ℝ) (hσ : ∀ x y, σ x y = -σ y x)
    {u : ℂ → F} {Du : ℂ → ℂ →L[ℝ] F} {a b α β : ℝ} (ha : 0 < a) (hab : a ≤ b) (hαβ : α ≤ β)
    (hu : ContDiffOn ℝ 2 u {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    (hDu : ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → fderiv ℝ u z = Du z)
    (huc : ContinuousOn u {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b})
    (hDc : ContinuousOn Du {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}) (q : F) :
    ∫ r in a..b, r * ∫ θ in α..β,
        σ (Du (circleMap 0 r θ) 1) (Du (circleMap 0 r θ) Complex.I) =
      (1 / 2) * (∫ θ in α..β, σ (u (circleMap 0 b θ) - q)
          (Du (circleMap 0 b θ) (circleMap 0 b θ * Complex.I))) -
        (1 / 2) * (∫ θ in α..β, σ (u (circleMap 0 a θ) - q)
          (Du (circleMap 0 a θ) (circleMap 0 a θ * Complex.I))) -
        (1 / 2) * (∫ r in a..b, σ (u (circleMap 0 r β) - q) (Du (circleMap 0 r β) (circleMap 0 1 β))) +
        (1 / 2) * ∫ r in a..b, σ (u (circleMap 0 r α) - q) (Du (circleMap 0 r α) (circleMap 0 1 α)) := by
  classical
  set U : Set ℂ := {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} with hUdef
  set Ac : Set ℂ := {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} with hAc
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  set D2 := fderiv ℝ (fderiv ℝ u) with hD2
  set e : ℝ → ℂ := fun θ => circleMap 0 1 θ with he
  set P : ℝ × ℝ → ℂ := fun p => circleMap 0 p.1 p.2 with hP
  set R : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo α β with hR
  have hz : ∀ r θ : ℝ, circleMap 0 r θ = (r : ℂ) * e θ := by
    intro r θ; simp [he, circleMap]
  have hPd : Differentiable ℝ P := by
    simp only [hP]; unfold circleMap; fun_prop
  have hed : Differentiable ℝ e := by
    simp only [he]; unfold circleMap; fun_prop
  have hmemU : ∀ r θ : ℝ, r ∈ Ioo a b → θ ∈ Ioo α β → circleMap 0 r θ ∈ U := by
    intro r θ hr _
    have hr0 : 0 < r := lt_trans ha hr.1
    refine ⟨?_, ?_⟩
    · rw [norm_circleMap_zero, abs_of_pos hr0]; exact hr.1
    · rw [norm_circleMap_zero, abs_of_pos hr0]; exact hr.2
  have hmemAc : ∀ r θ : ℝ, r ∈ Icc a b → θ ∈ Icc α β → circleMap 0 r θ ∈ Ac := by
    intro r θ hr _
    have hr0 : 0 < r := lt_of_lt_of_le ha hr.1
    refine ⟨?_, ?_⟩
    · rw [norm_circleMap_zero, abs_of_pos hr0]; exact hr.1
    · rw [norm_circleMap_zero, abs_of_pos hr0]; exact hr.2
  have hdu : ∀ z ∈ U, HasFDerivAt u (Du z) z := fun z hz => by
    rw [← hDu z hz.1 hz.2]
    exact ((hu.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by norm_num)
  have hd2 : ∀ z ∈ U, HasFDerivAt Du (D2 z) z := fun z hz => by
    have h := ((hu1.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hz] with w hw
    exact (hDu w hw.1 hw.2).symm
  have hsym : ∀ z ∈ U, ∀ v w, D2 z v w = D2 z w v := by
    intro z hz v w
    exact (hu.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by simp) v w
  -- the two components of the vector field in `(r, θ)` coordinates
  set Fr : ℝ × ℝ → ℝ := fun p => σ (u (P p) - q) (Du (P p) (P p * Complex.I)) with hFr
  set Gθ : ℝ × ℝ → ℝ := fun p => -σ (u (P p) - q) (Du (P p) (e p.2)) with hGθ
  have hFrd : ∀ p : ℝ × ℝ, p ∈ R → DifferentiableAt ℝ Fr p := by
    intro p hp
    have hPU : P p ∈ U := hmemU p.1 p.2 hp.1 hp.2
    have h1 : DifferentiableAt ℝ (fun p => u (P p) - q) p :=
      ((hdu _ hPU).differentiableAt.comp p (hPd p)).sub_const q
    have h2 : DifferentiableAt ℝ (fun p => Du (P p)) p :=
      (hd2 _ hPU).differentiableAt.comp p (hPd p)
    have h3 : DifferentiableAt ℝ (fun p => P p * Complex.I) p := (hPd p).mul_const _
    exact (σ.differentiableAt.comp p h1).clm_apply (h2.clm_apply h3)
  have hGd : ∀ p : ℝ × ℝ, p ∈ R → DifferentiableAt ℝ Gθ p := by
    intro p hp
    have hPU : P p ∈ U := hmemU p.1 p.2 hp.1 hp.2
    have h1 : DifferentiableAt ℝ (fun p => u (P p) - q) p :=
      ((hdu _ hPU).differentiableAt.comp p (hPd p)).sub_const q
    have h2 : DifferentiableAt ℝ (fun p => Du (P p)) p :=
      (hd2 _ hPU).differentiableAt.comp p (hPd p)
    have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ => e p.2) p :=
      (hed p.2).comp p differentiableAt_snd
    exact ((σ.differentiableAt.comp p h1).clm_apply (h2.clm_apply h3)).neg
  have hzr : ∀ r θ : ℝ, HasDerivAt (fun t : ℝ => circleMap 0 t θ) (e θ) r := by
    intro r θ
    have : HasDerivAt (fun t : ℝ => (t : ℂ) * e θ) ((1 : ℝ) * e θ) r :=
      ((hasDerivAt_id r).ofReal_comp).mul_const (e θ)
    simpa [← hz] using this
  have hr_part : ∀ r θ : ℝ, (r, θ) ∈ R →
      fderiv ℝ Fr (r, θ) (1, 0) =
        σ (Du (circleMap 0 r θ) (e θ)) (Du (circleMap 0 r θ) (circleMap 0 r θ * Complex.I)) +
        σ (u (circleMap 0 r θ) - q) (D2 (circleMap 0 r θ) (e θ) (circleMap 0 r θ * Complex.I) +
          Du (circleMap 0 r θ) (e θ * Complex.I)) := by
    intro r θ hr
    set z := circleMap 0 r θ
    have hzU : z ∈ U := hmemU r θ hr.1 hr.2
    have hline : HasDerivAt (fun t : ℝ => ((t, θ) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
    have h1 := (hFrd (r, θ) hr).hasFDerivAt.comp_hasDerivAt r hline
    have hA : HasDerivAt (fun t => u (circleMap 0 t θ) - q) (Du z (e θ)) r :=
      ((hdu z hzU).comp_hasDerivAt r (hzr r θ)).sub_const q
    have hσA := σ.hasFDerivAt.comp_hasDerivAt r hA
    have hDD : HasDerivAt (fun t => Du (circleMap 0 t θ)) (D2 z (e θ)) r :=
      (hd2 z hzU).comp_hasDerivAt r (hzr r θ)
    have hB := hDD.clm_apply ((hzr r θ).mul_const Complex.I)
    have h2 := hσA.clm_apply hB
    exact h1.unique h2
  have hθ_part : ∀ r θ : ℝ, (r, θ) ∈ R →
      fderiv ℝ Gθ (r, θ) (0, 1) =
        -(σ (Du (circleMap 0 r θ) (circleMap 0 r θ * Complex.I)) (Du (circleMap 0 r θ) (e θ)) +
        σ (u (circleMap 0 r θ) - q) (D2 (circleMap 0 r θ) (circleMap 0 r θ * Complex.I) (e θ) +
          Du (circleMap 0 r θ) (e θ * Complex.I))) := by
    intro r θ hr
    set z := circleMap 0 r θ
    have hzU : z ∈ U := hmemU r θ hr.1 hr.2
    have hline : HasDerivAt (fun t : ℝ => ((r, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) θ :=
      (hasDerivAt_const θ r).prodMk (hasDerivAt_id θ)
    have h1 := (hGd (r, θ) hr).hasFDerivAt.comp_hasDerivAt θ hline
    have hzθ : HasDerivAt (fun t => circleMap 0 r t) (z * Complex.I) θ := hasDerivAt_circleMap 0 r θ
    have heθ : HasDerivAt e (e θ * Complex.I) θ := hasDerivAt_circleMap 0 1 θ
    have hA : HasDerivAt (fun t => u (circleMap 0 r t) - q) (Du z (z * Complex.I)) θ :=
      ((hdu z hzU).comp_hasDerivAt θ hzθ).sub_const q
    have hσA := σ.hasFDerivAt.comp_hasDerivAt θ hA
    have hDD : HasDerivAt (fun t => Du (circleMap 0 r t)) (D2 z (z * Complex.I)) θ :=
      (hd2 z hzU).comp_hasDerivAt θ hzθ
    have hB := hDD.clm_apply heθ
    have h2 := (hσA.clm_apply hB).neg
    exact h1.unique h2
  -- the pointwise divergence
  have hlin : ∀ (L : ℂ →L[ℝ] F) (w : ℂ), ‖w‖ = 1 →
      σ (L w) (L (w * Complex.I)) = σ (L 1) (L Complex.I) := by
    intro L w hw
    have hw2 : w.re * w.re + w.im * w.im = 1 := by
      have := Complex.normSq_eq_norm_sq w
      rw [hw, Complex.normSq_apply] at this; linarith
    have e1 : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp
    have e2 : w * Complex.I = (-w.im) • (1 : ℂ) + w.re • Complex.I := by
      apply Complex.ext <;> simp
    have hXX : σ (L 1) (L 1) = 0 := by have := hσ (L 1) (L 1); linarith
    have hYY : σ (L Complex.I) (L Complex.I) = 0 := by
      have := hσ (L Complex.I) (L Complex.I); linarith
    have hYX := hσ (L Complex.I) (L 1)
    have hL1 : L w = w.re • L 1 + w.im • L Complex.I := by
      conv_lhs => rw [e1]
      rw [map_add, map_smul, map_smul]
    have hL2 : L (w * Complex.I) = (-w.im) • L 1 + w.re • L Complex.I := by
      rw [e2, map_add, map_smul, map_smul]
    rw [hL1, hL2]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hXX, hYY, hYX]
    linear_combination (σ (L 1) (L Complex.I)) * hw2
  have hdiv : ∀ r θ : ℝ, (r, θ) ∈ R →
      fderiv ℝ Fr (r, θ) (1, 0) + fderiv ℝ Gθ (r, θ) (0, 1) =
        2 * (r * σ (Du (circleMap 0 r θ) 1) (Du (circleMap 0 r θ) Complex.I)) := by
    intro r θ hr
    rw [hr_part r θ hr, hθ_part r θ hr, hsym _ (hmemU r θ hr.1 hr.2) (e θ)]
    set z := circleMap 0 r θ
    have hzI : z * Complex.I = r • (e θ * Complex.I) := by
      rw [show z = (r : ℂ) * e θ from hz r θ, Complex.real_smul]; ring
    have hen : ‖e θ‖ = 1 := by simp [he, norm_circleMap_zero]
    have key : σ (Du z (e θ)) (Du z (z * Complex.I)) = r * σ (Du z 1) (Du z Complex.I) := by
      rw [hzI, map_smul, map_smul, smul_eq_mul, hlin (Du z) (e θ) hen]
    have key2 : σ (Du z (z * Complex.I)) (Du z (e θ)) = -σ (Du z (e θ)) (Du z (z * Complex.I)) :=
      hσ _ _
    rw [key2, key]
    ring
  -- derivatives, cut off outside the open rectangle
  set f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun x => if x ∈ R then fderiv ℝ Fr x else 0 with hf'
  set g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun x => if x ∈ R then fderiv ℝ Gθ x else 0 with hg'
  set H : ℝ × ℝ → ℝ := fun x => 2 * (x.1 * σ (Du (P x) 1) (Du (P x) Complex.I)) with hH
  have hfg : ∀ x : ℝ × ℝ, f' x (1, 0) + g' x (0, 1) = R.indicator H x := by
    rintro ⟨r, θ⟩
    by_cases hx : (r, θ) ∈ R
    · simp only [hf', hg', if_pos hx, indicator_of_mem hx]
      exact hdiv r θ hx
    · simp [hf', hg', hx]
  have hrect : ∀ x ∈ [[a, b]] ×ˢ [[α, β]], x.1 ∈ Icc a b ∧ x.2 ∈ Icc α β := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩; rw [uIcc_of_le hab] at hr; rw [uIcc_of_le hαβ] at hθ; exact ⟨hr, hθ⟩
  have hPc : ContinuousOn P ([[a, b]] ×ˢ [[α, β]]) := hPd.continuous.continuousOn
  have hmapsAc : MapsTo P ([[a, b]] ×ˢ [[α, β]]) Ac := fun x hx =>
    hmemAc x.1 x.2 (hrect x hx).1 (hrect x hx).2
  have hcuP : ContinuousOn (fun x => u (P x)) ([[a, b]] ×ˢ [[α, β]]) := huc.comp hPc hmapsAc
  have hcDP : ContinuousOn (fun x => Du (P x)) ([[a, b]] ×ˢ [[α, β]]) := hDc.comp hPc hmapsAc
  have hHc : ContinuousOn H ([[a, b]] ×ˢ [[α, β]]) :=
    continuousOn_const.mul (continuousOn_fst.mul
      ((σ.continuous.comp_continuousOn (hcDP.clm_apply continuousOn_const)).clm_apply
        (hcDP.clm_apply continuousOn_const)))
  have hFrc : ContinuousOn Fr ([[a, b]] ×ˢ [[α, β]]) :=
    (σ.continuous.comp_continuousOn (hcuP.sub continuousOn_const)).clm_apply
      (hcDP.clm_apply (hPc.mul continuousOn_const))
  have hGc : ContinuousOn Gθ ([[a, b]] ×ˢ [[α, β]]) :=
    ((σ.continuous.comp_continuousOn (hcuP.sub continuousOn_const)).clm_apply
      (hcDP.clm_apply ((hed.continuous.comp continuous_snd).continuousOn))).neg
  have hRm : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hmin : Ioo (min a b) (max a b) ×ˢ Ioo (min α β) (max α β) = R := by
    rw [min_eq_left hab, max_eq_right hab, min_eq_left hαβ, max_eq_right hαβ]
  have hDiv := integral2_divergence_prod_of_hasFDerivAt Fr Gθ f' g' a α b β hFrc hGc
    (fun x hx => by
      rw [hmin] at hx
      simp only [hf', if_pos hx]; exact (hFrd x hx).hasFDerivAt)
    (fun x hx => by
      rw [hmin] at hx
      simp only [hg', if_pos hx]; exact (hGd x hx).hasFDerivAt)
    (by
      have hI : IntegrableOn H ([[a, b]] ×ˢ [[α, β]]) :=
        hHc.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
      refine (hI.indicator hRm).congr_fun (fun x _ => (hfg x).symm)
        (measurableSet_uIcc.prod measurableSet_uIcc))
  -- simplify the two sides
  have hL : ∫ r in a..b, ∫ θ in α..β, f' (r, θ) (1, 0) + g' (r, θ) (0, 1) =
      2 * ∫ r in a..b, r * ∫ θ in α..β,
        σ (Du (circleMap 0 r θ) 1) (Du (circleMap 0 r θ) Complex.I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume b] with r hrb hr
    rw [uIoc_of_le hab] at hr
    have hr' : r ∈ Ioo a b := ⟨hr.1, lt_of_le_of_ne hr.2 hrb⟩
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume β] with θ hθπ hθ
    rw [uIoc_of_le hαβ] at hθ
    have hmem : (r, θ) ∈ R := ⟨hr', hθ.1, lt_of_le_of_ne hθ.2 hθπ⟩
    rw [hfg, indicator_of_mem hmem]
  have hGβ : (∫ r in a..b, Gθ (r, β)) = -∫ r in a..b, σ (u (circleMap 0 r β) - q)
      (Du (circleMap 0 r β) (circleMap 0 1 β)) := intervalIntegral.integral_neg
  have hGα : (∫ r in a..b, Gθ (r, α)) = -∫ r in a..b, σ (u (circleMap 0 r α) - q)
      (Du (circleMap 0 r α) (circleMap 0 1 α)) := intervalIntegral.integral_neg
  have e1 : (∫ θ in α..β, Fr (b, θ)) = ∫ θ in α..β, σ (u (circleMap 0 b θ) - q)
      (Du (circleMap 0 b θ) (circleMap 0 b θ * Complex.I)) := rfl
  have e2 : (∫ θ in α..β, Fr (a, θ)) = ∫ θ in α..β, σ (u (circleMap 0 a θ) - q)
      (Du (circleMap 0 a θ) (circleMap 0 a θ * Complex.I)) := rfl
  rw [hL, hGβ, hGα, e1, e2] at hDiv
  linarith

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real Interval

theorem solution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (σ : F →L[ℝ] F →L[ℝ] ℝ) (hσ : ∀ x y, σ x y = -σ y x)
    {u : ℂ → F} {Du : ℂ → ℂ →L[ℝ] F} {a b α β : ℝ} (ha : 0 < a) (hab : a ≤ b) (hαβ : α ≤ β)
    (hu : ContDiffOn ℝ 2 u {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    (hDu : ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → fderiv ℝ u z = Du z)
    (huc : ContinuousOn u {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b})
    (hDc : ContinuousOn Du {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}) (q : F) :
    ∫ r in a..b, r * ∫ θ in α..β,
        σ (Du (circleMap 0 r θ) 1) (Du (circleMap 0 r θ) Complex.I) =
      (1 / 2) * (∫ θ in α..β, σ (u (circleMap 0 b θ) - q)
          (Du (circleMap 0 b θ) (circleMap 0 b θ * Complex.I))) -
        (1 / 2) * (∫ θ in α..β, σ (u (circleMap 0 a θ) - q)
          (Du (circleMap 0 a θ) (circleMap 0 a θ * Complex.I))) -
        (1 / 2) * (∫ r in a..b, σ (u (circleMap 0 r β) - q) (Du (circleMap 0 r β) (circleMap 0 1 β))) +
        (1 / 2) * ∫ r in a..b, σ (u (circleMap 0 r α) - q) (Du (circleMap 0 r α) (circleMap 0 1 α)) :=
  integral_mul_integral_bilin_annularSector_eq_aux σ hσ ha hab hαβ hu hDu huc hDc q
