-- Prove2me | solution 1 for RoughSurfaceScattering.helmholtz_circle_mean
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T05:58:57.761307+00:00
-- url     : https://prove2.me/submissions/8a822927-87d0-4a65-ab32-2a6fe210e727
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_55.hex_6d.Thm_RoughSurfaceScattering_helmholtz_circle_mean_flux
import Theorems.hex_bf.hex_47.Thm_RoughSurfaceScattering_bessel0_integral_eq_unique

open MeasureTheory Filter Topology Set InnerProductSpace
open RoughSurfaceScattering

namespace CMF

lemma pt10_eq : pt 1 0 = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma pt01_eq : pt 0 1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [pt]

lemma lap_eq (f : R2 → ℂ) (y : R2) :
    Laplacian.laplacian f y =
      fderiv ℝ (fderiv ℝ f) y (pt 1 0) (pt 1 0) + fderiv ℝ (fderiv ℝ f) y (pt 0 1) (pt 0 1) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply, Fin.sum_univ_two, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, pt10_eq, pt01_eq]

noncomputable def gL (k : ℝ) : R2 →L[ℝ] ℂ :=
  (Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2)))

lemma gL_apply (k : ℝ) (y : R2) : gL k y = Complex.I * (k : ℂ) * ((y 0 : ℝ) : ℂ) := by
  simp [gL]

noncomputable def P (k : ℝ) (y : R2) : ℂ := Complex.exp (gL k y)

lemma hasFDerivAt_P (k : ℝ) (y : R2) : HasFDerivAt (P k) (Complex.exp (gL k y) • gL k) y :=
  (gL k).hasFDerivAt.cexp

lemma P_contDiff (k : ℝ) : ContDiff ℝ 2 (P k) :=
  Complex.contDiff_exp.comp (gL k).contDiff

lemma P_helm (k : ℝ) : IsHelmholtzOn univ k (P k) := by
  intro y _
  have h1 : fderiv ℝ (P k) = fun y => Complex.exp (gL k y) • gL k := by
    funext y; exact (hasFDerivAt_P k y).fderiv
  have h2 : HasFDerivAt (fun y => Complex.exp (gL k y) • gL k)
      ((Complex.exp (gL k y) • gL k).smulRight (gL k)) y :=
    (hasFDerivAt_P k y).smul_const (gL k)
  rw [lap_eq, h1, h2.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    gL_apply, P]
  simp [pt]
  ring_nf
  rw [Complex.I_sq]; ring

lemma pt_zero_polar (θ : ℝ) : pt (0 * Real.cos θ) (0 * Real.sin θ) = 0 := by
  ext i; fin_cases i <;> simp [pt]

end CMF

open CMF in
theorem solution (k : ℝ) :
    ∃ J : ℝ → ℂ, Continuous J ∧ J 0 = 1 ∧
      ∀ (V : Set R2) (w : R2 → ℂ), IsOpen V → ContDiffOn ℝ 2 w V → IsHelmholtzOn V k w →
        ∀ (x : R2) (s : ℝ), 0 ≤ s → Metric.closedBall x s ⊆ V →
          ∫ θ in (0 : ℝ)..(2 * Real.pi), w (x + pt (s * Real.cos θ) (s * Real.sin θ)) =
            2 * Real.pi * J s * w x := by
  set Mp : ℝ → ℂ := fun s => ∫ θ in (0 : ℝ)..(2 * Real.pi),
    P k (0 + pt (s * Real.cos θ) (s * Real.sin θ)) with hMp
  have hpc : Continuous fun q : ℝ × ℝ => pt (q.1 * Real.cos q.2) (q.1 * Real.sin q.2) := by
    have e : (fun q : ℝ × ℝ => pt (q.1 * Real.cos q.2) (q.1 * Real.sin q.2)) =
        fun q => (q.1 * Real.cos q.2) • pt 1 0 + (q.1 * Real.sin q.2) • pt 0 1 := by
      funext q; ext i; fin_cases i <;> simp [pt]
    rw [e]; fun_prop
  have hPc : Continuous (P k) := (P_contDiff k).continuous
  have hMpc : Continuous Mp := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hPc.comp (continuous_const.add hpc)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have M0 : ∀ g : R2 → ℂ, ∀ x : R2,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (x + pt (0 * Real.cos θ) (0 * Real.sin θ)) =
        2 * Real.pi * g x := by
    intro g x
    simp only [pt_zero_polar, add_zero, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul]
    push_cast; ring
  have Mp0 : Mp 0 = 2 * Real.pi := by
    rw [hMp]; dsimp only
    rw [M0 (P k) 0]
    simp [P, gL_apply]
  refine ⟨fun s => ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Mp s,
    continuous_const.mul hMpc, ?_, ?_⟩
  · dsimp only
    rw [Mp0]
    push_cast
    field_simp
  · intro V w hV hw hH x s hs hxs
    have key : ∫ θ in (0 : ℝ)..(2 * Real.pi), w (x + pt (s * Real.cos θ) (s * Real.sin θ)) =
        Mp s * w x := by
      rcases hs.lt_or_eq with hs0 | hs0
      · set Mw : ℝ → ℂ := fun t => ∫ θ in (0 : ℝ)..(2 * Real.pi),
          w (x + pt (t * Real.cos θ) (t * Real.sin θ)) with hMw
        obtain ⟨cw, dw⟩ := helmholtz_circle_mean_flux k V hV w hw hH x s hs0 hxs
        obtain ⟨cP, dP⟩ := helmholtz_circle_mean_flux k univ isOpen_univ (P k)
          (P_contDiff k).contDiffOn (P_helm k) 0 s hs0 (subset_univ _)
        have hf := bessel0_integral_eq_unique k s hs0 (fun t => Mw t - Mp t * w x)
          (cw.sub (cP.mul continuousOn_const)) ?_ ?_ s ⟨hs, le_rfl⟩
        · exact sub_eq_zero.mp hf
        · intro t ht
          obtain ⟨d1, h1, e1⟩ := dw t ht
          obtain ⟨d2, h2, e2⟩ := dP t ht
          refine ⟨d1 - d2 * w x, h1.sub (h2.mul_const (w x)), ?_⟩
          have ii : ∀ M : ℝ → ℂ, ContinuousOn M (Icc 0 s) →
              IntervalIntegrable (fun t' : ℝ => (t' : ℂ) * M t') volume 0 t := by
            intro M hM
            apply ContinuousOn.intervalIntegrable
            rw [uIcc_of_le ht.1.le]
            exact (Complex.continuous_ofReal.continuousOn.mul hM).mono
              (Icc_subset_Icc le_rfl ht.2.le)
          have e3 : (fun t' : ℝ => (t' : ℂ) * (Mw t' - Mp t' * w x)) =
              fun t' : ℝ => (t' : ℂ) * Mw t' - ((t' : ℂ) * Mp t') * w x := by
            funext t'; ring
          rw [e3, intervalIntegral.integral_sub (ii Mw cw) ((ii Mp cP).mul_const (w x)),
            intervalIntegral.integral_mul_const]
          have e2' : (t : ℂ) * d2 = -((k : ℂ) ^ 2) * ∫ t' in (0 : ℝ)..t, (t' : ℂ) * Mp t' := e2
          linear_combination e1 - (w x) * e2'
        · show Mw 0 - Mp 0 * w x = 0
          rw [hMw]; dsimp only
          rw [M0 w x, Mp0]; ring
      · subst hs0
        rw [M0 w x, Mp0]
    rw [key]
    push_cast
    field_simp
