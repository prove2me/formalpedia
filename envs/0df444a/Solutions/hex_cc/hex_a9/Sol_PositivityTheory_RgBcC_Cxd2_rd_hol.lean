-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxd2.rd_hol
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T13:56:19.030993+00:00
-- url     : https://prove2.me/submissions/6be5a684-6c1d-4d97-9671-0109620875a5

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_AtTraceT
import Definitions.hex_3a.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_HasDerivAtRmOne
import Theorems.hex_c9.hex_f0.Thm_PositivityTheory_RgBcC_rmLaws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxd2
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
section AuxCD
variable {m : Type} [Fintype m] [DecidableEq m]


theorem cd_entry_aux (i j : m) : ContDiff ℝ ∞ (fun x : Matrix m m ℂ => x i j) := by
  have h1 : ContDiff ℝ ∞ (fun x : Matrix m m ℂ => x i) := contDiff_apply ℝ (m → ℂ) i
  exact (contDiff_apply ℝ ℂ j).comp h1

theorem cd_det_aux : ContDiff ℝ ∞ (fun x : Matrix m m ℂ => x.det) := by
  simp only [Matrix.det_apply]
  refine ContDiff.sum fun σ _ => ?_
  have : ContDiff ℝ ∞ (fun x : Matrix m m ℂ => ∏ i, x (σ i) i) :=
    contDiff_prod fun i _ => cd_entry_aux _ _
  simpa [Units.smul_def] using this.const_smul ((Equiv.Perm.sign σ : ℤ) : ℂ)

theorem cd_adj_aux : ContDiff ℝ ∞ (fun x : Matrix m m ℂ => x.adjugate) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  simp only [Matrix.adjugate_apply]
  refine cd_det_aux.comp ?_
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  by_cases ha : a = j
  · subst ha; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp only [Matrix.updateRow_ne ha]; exact cd_entry_aux a b

theorem cd_inv_aux : ContDiffOn ℝ ∞ (fun x : Matrix m m ℂ => x⁻¹) {x | x.det ≠ 0} := by
  have h : ∀ x : Matrix m m ℂ, x⁻¹ = (x.det)⁻¹ • x.adjugate := by
    intro x; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  simp only [h]
  have h1 : ContDiffOn ℝ ∞ (fun x : Matrix m m ℂ => (x.det)⁻¹) {x | x.det ≠ 0} :=
    (cd_det_aux (m := m)).contDiffOn.inv fun x hx => hx
  exact ContDiffOn.smul (𝕜 := ℝ) (𝕜' := ℂ) h1 (cd_adj_aux (m := m)).contDiffOn

end AuxCD

theorem rm_left_aux {n : ℕ} (lam : Fin n → ℤ) (x : Mat n) (hx : x ∈ GLs n) :
    HasFDerivAt (Rm lam)
      ((LinearMap.toContinuousLinearMap
        ({ toFun := fun M => Rm lam x * M, map_add' := fun M M' => Matrix.mul_add _ M M',
           map_smul' := fun c M => Matrix.mul_smul _ c M } :
          Matrix (Jd n lam) (Jd n lam) ℂ →ₗ[ℝ] Matrix (Jd n lam) (Jd n lam) ℂ)).comp
        ((fderiv ℝ (Rm lam) 1).comp (LinearMap.toContinuousLinearMap
          ({ toFun := fun y => x⁻¹ * y, map_add' := fun y y' => Matrix.mul_add _ y y',
             map_smul' := fun c y => Matrix.mul_smul _ c y } : Mat n →ₗ[ℝ] Mat n)))) x := by
  have hR := PositivityTheory.RgBcC.rmLaws n lam
  have hGo : IsOpen (GLs n) := isOpen_ne_fun (cd_det_aux (m := Fin n)).continuous continuous_const
  have hxu : IsUnit x.det := isUnit_iff_ne_zero.2 hx
  have hd1 : DifferentiableAt ℝ (Rm lam) 1 :=
    (hR.2.2.contDiffAt (hGo.mem_nhds (by simp [GLs]))).differentiableAt (by simp)
  set lx : Mat n →L[ℝ] Mat n := LinearMap.toContinuousLinearMap
    ({ toFun := fun y => x⁻¹ * y, map_add' := fun y y' => Matrix.mul_add _ y y',
       map_smul' := fun c y => Matrix.mul_smul _ c y } : Mat n →ₗ[ℝ] Mat n)
  set lm : Matrix (Jd n lam) (Jd n lam) ℂ →L[ℝ] Matrix (Jd n lam) (Jd n lam) ℂ :=
    LinearMap.toContinuousLinearMap
    ({ toFun := fun M => Rm lam x * M, map_add' := fun M M' => Matrix.mul_add _ M M',
       map_smul' := fun c M => Matrix.mul_smul _ c M } :
      Matrix (Jd n lam) (Jd n lam) ℂ →ₗ[ℝ] Matrix (Jd n lam) (Jd n lam) ℂ)
  have hd1' : HasFDerivAt (Rm lam) (fderiv ℝ (Rm lam) 1) (lx x) := by
    rw [show lx x = 1 from Matrix.nonsing_inv_mul x hxu]; exact hd1.hasFDerivAt
  have hg : HasFDerivAt (fun y => lm (Rm lam (lx y))) (lm.comp ((fderiv ℝ (Rm lam) 1).comp lx)) x :=
    lm.hasFDerivAt.comp x (hd1'.comp x lx.hasFDerivAt)
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hGo.mem_nhds hx] with y hy
  have hyu : IsUnit y.det := isUnit_iff_ne_zero.2 hy
  have hxy : IsUnit (x⁻¹ * y).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv]; exact hxu.ringInverse.mul hyu
  show Rm lam y = Rm lam x * Rm lam (x⁻¹ * y)
  rw [← hR.2.1 x _ hxu hxy, Matrix.mul_nonsing_inv_cancel_left _ _ hxu]

theorem solution (lam : Fin n → ℤ) (hD : AtDer) (hlam : Antitone lam) (N : Matrix (Jd n lam) (Jd n lam) ℂ)
    (i j : Jd n lam) {x : Mat n} (hx : x ∈ GLs n) (X : Mat n) :
    Rd X (fun y => (Rm lam y * N) i j) x = (Rm lam x * (∑ a, ∑ b, X a b • At lam a b) * N) i j := by
  have hxu : IsUnit x.det := isUnit_iff_ne_zero.2 hx
  let E : Matrix (Jd n lam) (Jd n lam) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => (M * N) i j
      map_add' := fun M M' => by simp [Matrix.add_mul]
      map_smul' := fun r M => by simp [Matrix.smul_mul] }
  have hf := E.hasFDerivAt.comp x (rm_left_aux lam x hx)
  unfold Rd
  refine (congrArg (fun T => T (x * X)) hf.fderiv).trans ?_
  show ((Rm lam x * (fderiv ℝ (Rm lam) 1) (x⁻¹ * (x * X))) * N) i j = _
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hxu]
  have e : (fderiv ℝ (Rm lam) 1) X = ∑ a, ∑ b, X a b • At lam a b := hD n lam hlam X
  rw [e]

