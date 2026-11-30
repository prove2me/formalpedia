-- Prove2me | solution 1 for ReciprocityTheory.DiscreteGroups.LocalClassField.restricted_multiplicative_h1_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T14:50:30.613498+00:00
-- url     : https://prove2.me/submissions/7b225b80-f160-496b-810b-5f5b980390c9

import Mathlib
import Definitions.hex_85.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_Duality
import Definitions.hex_9a.hex_58.Def_ReciprocityTheory_GroupCohomology_InfRes
import Definitions.hex_f4.hex_31.Def_ReciprocityTheory_GroupCohomology_FiveTerm
import Definitions.hex_15.hex_7c.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_KbarRepContAction
import Definitions.hex_37.hex_5e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RestrictedMultiplicativeH1Subsingleton
import Theorems.hex_1f.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_kbar_cocycle_subgroup
import Theorems.hex_1a.hex_c3.Thm_ReciprocityTheory_Coh_InflationRestrictionInvariants_memZ
import Theorems.hex_26.hex_6b.Thm_ReciprocityTheory_Coh_InflationRestrictionInvariants_mem_oneCoboundaries_iff
import Theorems.hex_da.hex_05.Thm_ReciprocityTheory_Coh_InflationRestrictionInvariants_mk_eq_zero_iff
import Theorems.hex_c3.hex_7d.Thm_ReciprocityTheory_Coh_InflationRestrictionInvariants_wach_d1_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1
open ReciprocityTheory.Coh ReciprocityTheory.Coh.InflationRestrictionInvariants
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
theorem _root_.solution (H : Subgroup (GK p K)) :
    Subsingleton (((kbarT p K).resSub H).H 1) := by
  refine ⟨fun x y => ?_⟩
  have h0 : ∀ x : ((kbarT p K).resSub H).H 1, x = 0 := by
    intro x
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [mk_eq_zero_iff, mem_oneCoboundaries_iff]
    have hz : ((kbarT p K).resSub H).coch.d 1 z.1 = 0 := (memZ z.1).1 z.2
    exact kbar_cocycle_subgroup p K H (fun h => z.1.1 (e1 h))
      (Continuous.comp z.1.2 (continuous_pi fun _ => continuous_id))
      ((wach_d1_eq_zero_iff _ z.1).1 hz)
  rw [h0 x, h0 y]
end ReciprocityTheory.DiscreteGroups.LocalClassField
