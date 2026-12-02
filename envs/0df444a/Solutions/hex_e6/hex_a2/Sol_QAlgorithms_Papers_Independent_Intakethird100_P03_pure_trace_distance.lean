-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P03.pure_trace_distance
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:12:38.30896+00:00
-- url     : https://prove2.me/submissions/0e8e1029-ef62-4a55-b54c-983647ddb77a

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Theorems.hex_45.hex_d9.Thm_AgnosticTNS_Aux_A37_pure_trace_distance
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

noncomputable section
open scoped Matrix MatrixOrder ComplexOrder
open Matrix

namespace Round2HKOT

private def reindexStarAlgEquiv {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) :
    Matrix I I ℂ ≃⋆ₐ[ℂ] Matrix J J ℂ :=
  { Matrix.reindexAlgEquiv ℂ ℂ e with
    map_star' := by intro M; rfl
    map_smul' := by intros; rfl }

private theorem trace_reindex {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (M : Matrix I I ℂ) :
    (Matrix.reindex e e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply]
  exact Equiv.sum_comp e.symm (fun i => M i i)

private theorem reindex_real_sqrt {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (M : Matrix I I ℂ) :
    Matrix.reindex e e (cfc Real.sqrt (Mᴴ * M)) =
      cfc Real.sqrt ((Matrix.reindex e e M)ᴴ * Matrix.reindex e e M) := by
  let f := reindexStarAlgEquiv e
  have heq : f (Mᴴ * M) = (Matrix.reindex e e M)ᴴ * Matrix.reindex e e M := by
    change Matrix.reindexAlgEquiv ℂ ℂ e (Mᴴ * M) = _
    rw [map_mul]
    rfl
  have hcont : Continuous f := by
    change Continuous (Matrix.reindex e e)
    exact continuous_pi (fun i => continuous_pi (fun j =>
      (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))))
  have h := StarAlgHomClass.map_cfc (S := ℂ) f Real.sqrt (Mᴴ * M)
    Real.continuous_sqrt.continuousOn hcont
    (IsSelfAdjoint.star_mul_self M) (by
      rw [heq]
      exact IsSelfAdjoint.star_mul_self _)
  change Matrix.reindex e e (cfc Real.sqrt (Mᴴ * M)) = _ at h
  simpa only [heq] using h

private theorem sqrt_bridge {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) : CFC.sqrt (Mᴴ * M) = cfc Real.sqrt (Mᴴ * M) := by
  rw [CFC.sqrt_eq_real_sqrt (Mᴴ * M)
    (Matrix.posSemidef_conjTranspose_mul_self M).nonneg]
  exact cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)

private theorem traceNorm_reindex {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (e : I ≃ J) (M : Matrix I I ℂ) :
    QAlgorithms.traceNorm (Matrix.reindex e e M) = QAlgorithms.traceNorm M := by
  unfold QAlgorithms.traceNorm
  rw [← reindex_real_sqrt, trace_reindex]

private theorem traceNorm_eq_wilde {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) : QAlgorithms.traceNorm M = WildeQIT.traceNorm M := by
  unfold QAlgorithms.traceNorm WildeQIT.traceNorm
  rw [sqrt_bridge]

private theorem reindex_mul_rect {I J K I' J' K' : Type*}
    [Fintype J] [Fintype J']
    (eI : I ≃ I') (eJ : J ≃ J') (eK : K ≃ K')
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    Matrix.reindex eI eJ A * Matrix.reindex eJ eK B =
      Matrix.reindex eI eK (A * B) :=
  Matrix.reindexLinearEquiv_mul ℂ ℂ eI eJ eK A B

end Round2HKOT

open QAlgorithms Round2HKOT

theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (x y : EuclideanSpace ℂ I) (hx : IsState x) (hy : IsState y) :
    traceNorm (pureDensity x - pureDensity y) =
      2 * Real.sqrt (1 - ‖inner ℂ x y‖ ^ 2) ∧
    traceNorm (pureDensity x - pureDensity y) ≤ 2 * ‖x - y‖ := by
  classical
  let e := Fintype.equivFin I
  let u : Fin (Fintype.card I) → ℂ := fun i => x (e.symm i)
  let v : Fin (Fintype.card I) → ℂ := fun i => y (e.symm i)
  change ‖x‖ = 1 at hx
  change ‖y‖ = 1 at hy
  have hu : ∑ i, ‖u i‖ ^ 2 = 1 := by
    calc
      _ = ∑ i, ‖x i‖ ^ 2 := Equiv.sum_comp e.symm (fun i => ‖x i‖ ^ 2)
      _ = ‖x‖ ^ 2 := (EuclideanSpace.norm_sq_eq x).symm
      _ = 1 := by rw [hx, one_pow]
  have hv : ∑ i, ‖v i‖ ^ 2 = 1 := by
    calc
      _ = ∑ i, ‖y i‖ ^ 2 := Equiv.sum_comp e.symm (fun i => ‖y i‖ ^ 2)
      _ = ‖y‖ ^ 2 := (EuclideanSpace.norm_sq_eq y).symm
      _ = 1 := by rw [hy, one_pow]
  have hInner : star u ⬝ᵥ v = inner ℂ x y := by
    simp only [dotProduct, Pi.star_apply, u, v, PiLp.inner_apply, RCLike.inner_apply']
    exact Equiv.sum_comp e.symm (fun i => star (x i) * y i)
  have hDensity : Matrix.reindex e e (pureDensity x - pureDensity y) =
      vecMulVec u (star u) - vecMulVec v (star v) := by
    rfl
  have hEq : traceNorm (pureDensity x - pureDensity y) =
      2 * Real.sqrt (1 - ‖inner ℂ x y‖ ^ 2) := by
    calc
      _ = traceNorm (Matrix.reindex e e (pureDensity x - pureDensity y)) :=
        (traceNorm_reindex e _).symm
      _ = WildeQIT.traceNorm (Matrix.reindex e e (pureDensity x - pureDensity y)) :=
        traceNorm_eq_wilde _
      _ = 2 * Real.sqrt (1 - ‖inner ℂ x y‖ ^ 2) := by
        rw [hDensity, AgnosticTNS.Aux.A37.pure_trace_distance u v hu hv, hInner]
  refine ⟨hEq, ?_⟩
  rw [hEq]
  apply mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _, ?_⟩
  have hdiff := norm_sub_sq (𝕜 := ℂ) x y
  change ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (inner ℂ x y).re + ‖y‖ ^ 2 at hdiff
  rw [hx, hy] at hdiff
  have hRe := Complex.re_le_norm (inner ℂ x y)
  nlinarith [sq_nonneg (‖inner ℂ x y‖ - 1)]
