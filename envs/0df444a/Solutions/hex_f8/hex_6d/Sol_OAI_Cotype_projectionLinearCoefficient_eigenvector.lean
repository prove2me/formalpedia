-- Prove2me | solution 1 for OAI.Cotype.projectionLinearCoefficient_eigenvector
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T21:09:21.339658+00:00
-- url     : https://prove2.me/submissions/4dcf2ad9-9a0e-4ff2-a6d1-20ecc57c5db8

import Mathlib
import Definitions.hex_92.hex_f0.Def_Cotype
import Definitions.hex_d1.hex_d4.Def_OAI_Analysis_Cotype_ComplexDualLift
import Definitions.hex_84.hex_2c.Def_OAI_Analysis_Cotype_Cube
import Definitions.hex_65.hex_30.Def_OAI_Analysis_Cotype_Target
import Definitions.hex_7d.hex_c6.Def_OAI_Analysis_Cotype_Moments
import Definitions.hex_a7.hex_2c.Def_OAI_Analysis_Cotype_Fourier
import Definitions.hex_0b.hex_cd.Def_OAI_Analysis_Cotype_ScalarWalsh
import Definitions.hex_3f.hex_f6.Def_OAI_Analysis_Cotype_VectorWalsh
import Definitions.hex_13.hex_ae.Def_OAI_Analysis_Cotype_WalshNorm
import Definitions.hex_c4.hex_bc.Def_OAI_Analysis_Cotype_WalshCoordinates
import Definitions.hex_f0.hex_05.Def_OAI_Analysis_Cotype_WalshDuality
import Definitions.hex_e7.hex_e2.Def_OAI_Analysis_Cotype_CubeNoise
import Definitions.hex_55.hex_df.Def_OAI_Analysis_Cotype_ProjectionProducts
import Definitions.hex_ae.hex_d7.Def_OAI_Analysis_Cotype_UniformL1
import Definitions.hex_62.hex_f4.Def_OAI_Analysis_Cotype_BConvexity
import Definitions.hex_88.hex_06.Def_OAI_Analysis_Cotype_ProjectionAverages
import Definitions.hex_aa.hex_cc.Def_OAI_Analysis_Cotype_ProjectionSemigroup
import Definitions.hex_19.hex_f5.Def_OAI_Analysis_Cotype_ProjectionSemigroupBasics
import Definitions.hex_fb.hex_73.Def_OAI_Analysis_Cotype_ProjectionSpectrum
import Definitions.hex_aa.hex_da.Def_OAI_Analysis_Cotype_ComplexProjectionPolynomial
import Definitions.hex_33.hex_9d.Def_OAI_Analysis_Cotype_ComplexProjectionSpectrum
import Definitions.hex_79.hex_9d.Def_OAI_Analysis_Cotype_ProjectionGenerator
import Definitions.hex_04.hex_e9.Def_OAI_Analysis_Cotype_PowerGapInverse
import Definitions.hex_40.hex_b2.Def_OAI_Analysis_Cotype_ExponentialIntegral
import Definitions.hex_65.hex_c5.Def_OAI_Analysis_Cotype_ProjectionResolvent
import Definitions.hex_96.hex_7d.Def_OAI_Analysis_Cotype_SectorResolvent
import Definitions.hex_75.hex_df.Def_OAI_Analysis_Cotype_FiniteContour
import Definitions.hex_d0.hex_f0.Def_OAI_Analysis_Cotype_NoiseHypercontractivity
import Definitions.hex_9d.hex_47.Def_OAI_Analysis_Cotype_QuadraticTypeTensor
import Definitions.hex_63.hex_d3.Def_OAI_Analysis_Cotype_WalshAmplification
import Definitions.hex_df.hex_a7.Def_OAI_Analysis_Cotype_FiniteL2Dual
import Definitions.hex_fc.hex_44.Def_OAI_Analysis_Cotype_DualMomentLifts
import Definitions.hex_96.hex_79.Def_OAI_Analysis_Cotype_FiniteSupDual
import Definitions.hex_fd.hex_c9.Def_OAI_Analysis_Cotype_PrimalMomentLifts
import Definitions.hex_ee.hex_eb.Def_OAI_Analysis_Cotype_CotypeAmplification
import Definitions.hex_9a.hex_93.Def_OAI_Analysis_Cotype_TypeCotypeDuality
import Definitions.hex_c1.hex_1f.Def_OAI_Analysis_Cotype_Rectangles
import Definitions.hex_6f.hex_bf.Def_OAI_Analysis_Cotype_BinaryRank
import Definitions.hex_d5.hex_30.Def_OAI_Analysis_Cotype_BiasedFourier
import Definitions.hex_53.hex_89.Def_OAI_Analysis_Cotype_Damping
import Definitions.hex_ab.hex_83.Def_OAI_Analysis_Cotype_WalshExactPairing
import Definitions.hex_cb.hex_0f.Def_OAI_Analysis_Cotype_WalshSymmetry
import Definitions.hex_b2.hex_21.Def_OAI_Analysis_Cotype_CubeCoordinateProjections

open OAI OAI.Cotype
open scoped BigOperators
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem h50e_pp {n : ℕ} (Q : Fin n → X →L[ℝ] X) (c : Fin n → ℝ) (x : X)
    (h : ∀ j, Q j x = c j • x) : projectionProduct Q x = (∏ j, c j) • x := by
  induction n with
  | zero => simp [projectionProduct]
  | succ n ih =>
    simp only [projectionProduct, ContinuousLinearMap.mul_apply]
    rw [ih (fun j => Q j.succ) (fun j => c j.succ) (fun j => h j.succ), map_smul, h 0, smul_smul,
      Fin.prod_univ_succ, mul_comm]

theorem solution {n : ℕ} (P : Fin n → X →L[ℝ] X)
    (p : Cube n) (x : X) (h : ∀ i, P i x = (if p i then (0 : ℝ) else 1) • x) :
    projectionLinearCoefficient P x = ∑ i : Fin n, if p = unitIndex i then x else 0 := by
  classical
  unfold projectionLinearCoefficient
  rw [ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hS := h50e_pp (fun j => if decide (j ≠ i) = true then P j else 1)
    (fun j => if j ≠ i then (if p j then (0:ℝ) else 1) else 1) x (fun j => by
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, h j])
  rw [ContinuousLinearMap.mul_apply]
  unfold projectionSubset
  rw [hS, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, h i]
  have e : ∀ (c d : ℝ), c • (x - d • x) = (c * (1 - d)) • x := fun c d => by module
  rw [e]
  have hc : (∏ j, if j ≠ i then (if p j then (0:ℝ) else 1) else 1) * (1 - if p i then (0:ℝ) else 1)
      = if p = unitIndex i then 1 else 0 := by
    by_cases hp : p = unitIndex i
    · subst hp
      rw [if_pos rfl]
      have : ∀ j, (if j ≠ i then (if unitIndex i j then (0:ℝ) else 1) else 1) = 1 := by
        intro j; by_cases hj : j = i
        · simp [hj]
        · simp [hj, unitIndex, Ne.symm hj]
      rw [Finset.prod_congr rfl (fun j _ => this j)]; simp [unitIndex]
    · rw [if_neg hp]
      by_cases hpi : p i = true
      · obtain ⟨j, hj⟩ : ∃ j, p j ≠ unitIndex i j := by
          by_contra hc; push Not at hc; exact hp (funext hc)
        have hji : j ≠ i := by
          rintro rfl; simp [unitIndex, hpi] at hj
        have hpj : p j = true := by
          simp [unitIndex, Ne.symm hji] at hj; exact hj
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, hpj]), zero_mul]
      · simp [hpi]
  rw [hc, ite_smul, one_smul, zero_smul]

