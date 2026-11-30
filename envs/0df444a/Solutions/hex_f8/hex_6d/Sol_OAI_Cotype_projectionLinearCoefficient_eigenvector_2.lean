-- Prove2me | solution 2 for OAI.Cotype.projectionLinearCoefficient_eigenvector
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T23:07:59.603177+00:00
-- url     : https://prove2.me/submissions/3ca38c08-1875-401d-b021-5f3e27525b28

-- Generated from openai/math@1581d4c lean/OAI/Analysis/Cotype/ProjectionEigenvectors.lean:L32-L74
-- (upload_full_project.md Phase 4): solution for node OAI.Cotype.projectionLinearCoefficient_eigenvector. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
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

-- ---- from OAI.Analysis.Cotype.ProjectionEigenvectors ----
-- Lean 4.33.1 equivalents of the upstream Lean 4.34 theorem names.
private theorem ite_eq_left.{u} {c : Prop} {h : Decidable c} (hc : c) {α : Sort u} {t e : α} : (ite c t e) = t := @if_pos c h hc α t e
private theorem ite_eq_right.{u} {c : Prop} {h : Decidable c} (hc : ¬c) {α : Sort u} {t e : α} : (ite c t e) = e := @if_neg c h hc α t e

namespace OAI

noncomputable section
open scoped BigOperators
namespace Cotype
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem projectionProduct_eigenvector {n : ℕ} (P : Fin n → X →L[ℝ] X)
    (c : Fin n → ℝ) (x : X) (h : ∀ i, P i x = c i • x) :
    projectionProduct P x = (∏ i, c i) • x := by
  induction n with
  | zero => simp [projectionProduct]
  | succ n ih =>
    change P 0 (projectionProduct (fun i => P i.succ) x) = _
    rw [ih _ _ (fun i => h i.succ), map_smul, h 0, smul_smul, Fin.prod_univ_succ, mul_comm]

theorem projectionSubset_eigenvector {n : ℕ} (P : Fin n → X →L[ℝ] X)
    (c : Fin n → ℝ) (x : X) (h : ∀ i, P i x = c i • x) (ε : Cube n) :
    projectionSubset P ε x = (∏ i, if ε i then c i else 1) • x := by
  apply projectionProduct_eigenvector
  intro i
  cases ε i <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · simp
  · exact h i

theorem projectionLinearCoefficient_eigenvector {n : ℕ} (P : Fin n → X →L[ℝ] X)
    (p : Cube n) (x : X) (h : ∀ i, P i x = (if p i then (0 : ℝ) else 1) • x) :
    projectionLinearCoefficient P x = ∑ i : Fin n, if p = unitIndex i then x else 0 := by
  classical
  have he i : (1-P i) (projectionSubset P (fun j => decide (j ≠ i)) x) =
      if p = unitIndex i then x else 0 := by
    rw [projectionSubset_eigenvector P _ x h]
    simp only [map_smul, sub_apply, one_apply_eq_self, h]
    by_cases hi : p i = true
    · simp only [hi, ite_true, zero_smul, sub_zero]
      by_cases hall : ∀ j, j ≠ i → p j = false
      · have hp : p = unitIndex i := by
          funext j
          by_cases hj : j=i
          · subst j; simp [unitIndex, hi]
          · simp [hall j hj, unitIndex, Ne.symm hj]
        rw [ite_eq_left hp]
        have hprod : (∏ j, if decide (j ≠ i) then (if p j then (0 : ℝ) else 1) else 1) = 1 := by
          apply Finset.prod_eq_one
          intro j _
          by_cases hj : j=i
          · simp [hj]
          · simp [hj, hall j hj]
        rw [hprod, one_smul]
      · push Not at hall
        obtain ⟨j,hji,hpj⟩ := hall
        have hpj' : p j = true := by cases hq : p j <;> simp_all
        have hprod : (∏ j, if decide (j ≠ i) then (if p j then (0 : ℝ) else 1) else 1) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ j)
          simp [hji,hpj']
        have hne : p ≠ unitIndex i := by
          intro hh
          have := congrFun hh j
          simp [unitIndex, Ne.symm hji, hpj'] at this
        rw [hprod, zero_smul, ite_eq_right hne]
    · have hip : p i = false := by cases hq : p i <;> simp_all
      have hne : p ≠ unitIndex i := by
        intro hh
        have := congrFun hh i
        simp [unitIndex,hip] at this
      simp [hip,hne]
  simp only [projectionLinearCoefficient, sum_apply]
  exact Finset.sum_congr rfl (fun i _ => he i)

end Cotype

end

end OAI

-- ---- platform node ----
open OAI OAI.Cotype
open scoped BigOperators


theorem solution : type_of% @_root_.OAI.Cotype.projectionLinearCoefficient_eigenvector := @_root_.OAI.Cotype.projectionLinearCoefficient_eigenvector
