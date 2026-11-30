-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.eq_one_of_mem_leviIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:47:23.377898+00:00
-- url     : https://prove2.me/submissions/0ffeddad-a118-4a50-aa87-7ed8eac7dcd4

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Theorems.hex_f2.hex_d3.Thm_GroundTheory_Automorphic_GodementJacquet_isCompact_leviIntegral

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
theorem _root_.solution (θ : levi F n β →* NNReal) (hθ : Continuous θ)
    {k : levi F n β} (hk : k ∈ leviIntegral F n β) : θ k = 1 := by
  obtain ⟨B, hB⟩ := (isCompact_leviIntegral.image hθ).bddAbove
  have hle : ∀ x ∈ leviIntegral F n β, θ x ≤ 1 := by
    intro x hx
    by_contra h
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt B (not_le.1 h)
    exact absurd (hB ⟨x ^ j, pow_mem hx j, map_pow θ x j⟩) (not_le.2 hj)
  have h1 := hle k hk
  have h2 := hle k⁻¹ (inv_mem hk)
  have h3 : θ k * θ k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  by_contra hne
  have hlt : θ k < 1 := lt_of_le_of_ne h1 hne
  have : θ k * θ k⁻¹ < 1 := mul_lt_one_of_nonneg_of_lt_one_left zero_le hlt h2
  rw [h3] at this
  exact lt_irrefl _ this
end GroundTheory.Automorphic.GodementJacquet
