-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh___homology__of_lift_0791a8bb8126
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:09:11.918036+00:00
-- url     : https://prove2.me/submissions/8a09034e-2e4f-4ae6-a16a-772545eae327

import Mathlib
import Definitions.hex_f9.hex_e3.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_HomApplyHomApplyEqOfCompEq
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Theorems.hex_47.hex_85.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer


attribute [local simp] GroundTheory.ProfCoh.LeibnizPairing.homology_homologyπ

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
variable {SM SN : ShortComplex (CochainComplex (ModuleCat.{u} k) ℕ)}
  {P : CochainComplex (ModuleCat.{u} k) ℕ}
namespace GroundTheory.ProfCoh
theorem _root_.solution (hS : SM.ShortExact) (r : ℕ) (x₃ : SM.X₃.cycles r)
    (x₂ : SM.X₂.X r) (hx₂ : (SM.g.f r).hom x₂ = (SM.X₃.iCycles r).hom x₃)
    (x₁ : SM.X₁.cycles (r + 1))
    (hx₁ : (SM.f.f (r + 1)).hom ((SM.X₁.iCycles (r + 1)).hom x₁) = (SM.X₂.d r (r + 1)).hom x₂) :
    hS.δ r (r + 1) rfl ((SM.X₃.homologyπ r).hom x₃) = (SM.X₁.homologyπ (r + 1)).hom x₁ := by
  have hx₃ : (SM.X₃.d r (r + 1)).hom ((SM.X₃.iCycles r).hom x₃) = 0 :=
    iCycles_d_apply _ r (r + 1) x₃
  have key := hS.δ_apply r (r + 1) rfl ((SM.X₃.iCycles r).hom x₃) hx₃ x₂ hx₂
    ((SM.X₁.iCycles (r + 1)).hom x₁) hx₁ (r + 1 + 1) (by simp)
  have e3 : SM.X₃.cyclesMk ((SM.X₃.iCycles r).hom x₃) (r + 1)
      ((ComplexShape.up ℕ).next_eq' rfl) hx₃ = x₃ :=
    iCycles_hom_injective _ r (SM.X₃.i_cyclesMk _ _ _ _)
  have e1 : SM.X₁.cyclesMk ((SM.X₁.iCycles (r + 1)).hom x₁) (r + 1 + 1) (by simp)
      (hS.d_eq_zero_of_f_eq_d_apply r (r + 1) x₂ ((SM.X₁.iCycles (r + 1)).hom x₁) hx₁
        (r + 1 + 1)) = x₁ :=
    iCycles_hom_injective _ (r + 1) (SM.X₁.i_cyclesMk _ _ _ _)
  rw [← e3, ← e1]
  exact key
end GroundTheory.ProfCoh
