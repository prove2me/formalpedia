-- Prove2me | solution 1 for GlobalTheory.TestLat.Model.isMetric_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:32:27.702164+00:00
-- url     : https://prove2.me/submissions/912032a9-1dfc-4e9f-b928-b02bb1bc74ef

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_97.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSelfDualETwo
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open NumberField
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.TestLat GlobalTheory.TestLat.Model
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n N : ℕ} {C : Type}
namespace GlobalTheory.TestLat.Model
theorem _root_.solution : IsMetric ((4 : K) • (1 : Matrix (Fin 1) (Fin 1) K))
    fun _ => (2⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  intro v
  have h : ((2⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ = (2 : ℂ) • 1 := by
    apply Matrix.inv_eq_left_inv
    simp [smul_smul]
  refine ⟨by simp, ?_⟩
  simp only [h]
  ext a b
  fin_cases a; fin_cases b
  simp [Matrix.mul_apply, map_ofNat]
  norm_num
end GlobalTheory.TestLat.Model
