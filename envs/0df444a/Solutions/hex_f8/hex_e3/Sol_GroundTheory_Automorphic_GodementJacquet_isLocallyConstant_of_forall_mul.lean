-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.isLocallyConstant_of_forall_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:35:02.822517+00:00
-- url     : https://prove2.me/submissions/3b4bab3b-89ec-4175-b927-487f206bb60f

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_mul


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
theorem _root_.solution {X : Type*} {f : levi F n β → X}
    (h : ∀ m, ∃ V : Subgroup (levi F n β), IsOpen (V : Set (levi F n β)) ∧ ∀ k ∈ V, f (m * k) = f m) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro m
  obtain ⟨V, hVo, hV⟩ := h m
  refine ⟨(fun x => m⁻¹ * x) ⁻¹' V, hVo.preimage (continuous_const.mul continuous_id), ?_,
    fun x hx => ?_⟩
  · show m⁻¹ * m ∈ V
    rw [inv_mul_cancel]
    exact V.one_mem
  · have := hV _ hx
    rwa [mul_inv_cancel_left] at this
end GroundTheory.Automorphic.GodementJacquet
