-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_chernForm_isLinearMap_beaaf12bd46b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:52:11.997412+00:00
-- url     : https://prove2.me/submissions/b9521524-7a45-4d80-9ae0-0bd6765b4088

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_86.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_KaehlerBound
import Definitions.hex_0f.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_LinearWeights
import Theorems.hex_14.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_lincomb___d6eca3b5a7b8
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
variable {D : ℕ} {X : Type*} [TopologicalSpace X] {A : FinHolAtlas D X}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace Family
theorem _root_.solution (F : Family A) {Λ : Type*} [AddCommGroup Λ] [Module ℝ Λ]
    (c : Λ →ₗ[ℝ] (Fin F.m → ℝ)) (t : ℝ) (x y : X) :
    IsLinearMap ℝ fun lam => (F.chernForm (c lam) t).φ x y := by
  have h : ∀ lam, (F.chernForm (c lam) t).φ x y =
      ∑ i, c lam i * ((F.R i).θ + LocPot.ofFun ((F.sys i).ph t)).φ x y :=
    fun lam => lincomb_φ _ _ _ _ _
  constructor
  · intro a b
    rw [h (a + b), h a, h b, map_add, ← Finset.sum_add_distrib]
    simp only [Pi.add_apply, add_mul]
  · intro s a
    rw [h (s • a), h a, map_smul, smul_eq_mul, Finset.mul_sum]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
end Family
end GroundTheory.Heights₂.Heights.AnalyticLimit
