-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.blockOrd_of_mem_integralGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:28:18.419825+00:00
-- url     : https://prove2.me/submissions/7cb9f21d-383d-4894-86c2-d6c34c7219a2

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Theorems.hex_e7.hex_5e.Thm_GroundTheory_Automorphic_GodementJacquet_ord_det_eq_zero_of_integral
import Theorems.hex_93.hex_59.Thm_GroundTheory_Automorphic_GodementJacquet_leviBlock_inv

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
theorem _root_.solution (b : Set.range β) {k : levi F n β}
    (hk : (k : GL (Fin n) F) ∈ integralGL F n) : blockOrd F b k = 0 := by
  obtain ⟨h₁, h₂⟩ := (mem_integralGL_iff F n).1 hk
  refine ord_det_eq_zero_of_integral _ (fun i j => h₁ i.1 j.1) fun i j => ?_
  rw [← leviBlock_inv]
  exact h₂ i.1 j.1
end GroundTheory.Automorphic.GodementJacquet
