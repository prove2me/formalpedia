-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:41:00.444552+00:00
-- url     : https://prove2.me/submissions/3cf98996-0b02-4bf8-9e43-26cc7fccacb6

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_9d.hex_43.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockConv
import Theorems.hex_32.hex_45.Thm_GroundTheory_Automorphic_GodementJacquet_IsCentralCoeff_zpow_mul
import Theorems.hex_24.hex_0e.Thm_GroundTheory_Automorphic_GodementJacquet_centralUnif_zpow_mul_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Measure Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}
open GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff
variable {α : ℂ} {c : GL (Fin m) F → ℂ}
namespace GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff
theorem _root_.solution (hc : IsCentralCoeff m α c) : IsCentralCoeff m α⁻¹ (fun g => c g⁻¹) := by
  refine ⟨hc.continuous.comp continuous_inv, inv_ne_zero hc.ne_zero, fun g => ?_, ?_⟩
  · show c (centralUnif F m * g)⁻¹ = α⁻¹ * c g⁻¹
    have e := centralUnif_zpow_mul_comm (-1) g⁻¹
    have h2 := hc.zpow_mul (-1) g⁻¹
    rw [zpow_neg_one] at e h2
    rw [zpow_neg_one] at h2
    rw [mul_inv_rev, ← e, h2]
  · obtain ⟨C, hC, hCs⟩ := hc.support
    refine ⟨(fun g => g⁻¹) '' C, hC.image continuous_inv, fun g hg => ?_⟩
    obtain ⟨j, hj⟩ := hCs _ hg
    refine ⟨-j, ⟨_, hj, ?_⟩⟩
    show (centralUnif F m ^ j * g⁻¹)⁻¹ = _
    rw [mul_inv_rev, inv_inv, ← zpow_neg, ← centralUnif_zpow_mul_comm]
end GroundTheory.Automorphic.GodementJacquet.IsCentralCoeff
