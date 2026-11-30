-- Prove2me | solution 1 for GroundTheory.LocalField.localFourier_add_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T08:15:22.64651+00:00
-- url     : https://prove2.me/submissions/9db9f959-fef6-4af1-bb84-ea76dbb36a64

import Mathlib
import Definitions.hex_b8.hex_82.Def_GroundTheory_LocalFields_LocalFourierChar
import Definitions.hex_d8.hex_dd.Def_GroundTheory_LocalFields_LocalFourierSchwartz
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_62.hex_66.Thm_GroundTheory_LocalField_mul_mem_valBall
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]
variable (ψ : AddChar K Circle)
variable {ψ} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
include hψ hψ1
omit [BorelSpace K] [μ.IsAddHaarMeasure]
namespace GroundTheory.LocalField
theorem _root_.solution {f : K → ℂ} {M : ℤ} (hfM : ∀ x, f x ≠ 0 → x ∈ valBall K M) (y : K)
    {h : K} (hh : h ∈ valBall K (addCharConductor ψ - M)) :
    localFourier μ ψ f (y + h) = localFourier μ ψ f y := by
  unfold localFourier
  congr 1
  ext x
  by_cases hx : f x = 0
  · simp [hx]
  have : ψ (x * h) = 1 := isTrivialOn_addCharConductor hψ hψ1 _ (by
    have := mul_mem_valBall (hfM x hx) hh
    rwa [add_sub_cancel] at this)
  rw [mul_add, AddChar.map_add_eq_mul, this, mul_one]
end GroundTheory.LocalField
