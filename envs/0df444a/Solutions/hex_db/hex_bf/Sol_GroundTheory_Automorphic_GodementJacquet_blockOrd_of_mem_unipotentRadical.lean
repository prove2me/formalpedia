-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.blockOrd_of_mem_unipotentRadical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:40:33.201252+00:00
-- url     : https://prove2.me/submissions/1edeab41-7e8f-47ec-a85a-9645ee8902ab

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Theorems.hex_21.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_mul
import Theorems.hex_35.hex_2d.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_inv
import Theorems.hex_fe.hex_a2.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_of_mem_integralGL
import Theorems.hex_ed.hex_26.Thm_GroundTheory_Automorphic_GodementJacquet_exists_conj_mem_leviIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (b : Set.range β) {γ : Fin n → ℕ} {u : levi F n β}
    (hu : (u : GL (Fin n) F) ∈ unipotentRadical F n γ) : blockOrd F b u = 0 := by
  obtain ⟨t, ht⟩ := exists_conj_mem_leviIntegral hu
  have h := blockOrd_of_mem_integralGL b (Subgroup.mem_subgroupOf.1 ht)
  rw [blockOrd_mul, blockOrd_mul, blockOrd_inv] at h
  omega
end GroundTheory.Automorphic.GodementJacquet
