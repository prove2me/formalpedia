-- Prove2me | solution 1 for LateralTheory.E.SpreadPf.Lift.lift_polys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T17:00:47.661168+00:00
-- url     : https://prove2.me/submissions/d3d623ff-ab39-476e-968f-fb8ed0269bb8

import Definitions.hex_fc.hex_6d.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_EtSpreadsOf
import Definitions.hex_7a.hex_bd.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_LiftPolys
import Theorems.hex_ab.hex_93.Thm_P2M_LateralTheory_E_SpreadPf_Lift_map___map_c91be8b70ef0
import Theorems.hex_b6.hex_0f.Thm_LateralTheory_E_SpreadPf_Lift_lift_poly
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.SpreadPf LateralTheory.E.SpreadPf.Lift
variable {J : Type} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{0}} {c : Cocone D}
namespace LateralTheory.E.SpreadPf.Lift
theorem _root_.solution (hc : IsColimit c) {σ : Type} : ∀ (m : ℕ) (p : Fin m → MvPolynomial σ c.pt),
    ∃ (j : J) (q : Fin m → MvPolynomial σ (D.obj j)), ∀ i, MvPolynomial.map (c.ι.app j).hom (q i) = p i
  | 0, _ => ⟨IsFiltered.nonempty.some, fun i => i.elim0, fun i => i.elim0⟩
  | m + 1, p => by
    obtain ⟨j₁, q₁, h₁⟩ := solution hc m (fun i => p i.succ)
    obtain ⟨j₂, q₂, h₂⟩ := lift_poly hc (p 0)
    refine ⟨IsFiltered.max j₁ j₂, Fin.cons (MvPolynomial.map (D.map (IsFiltered.rightToMax j₁ j₂)).hom q₂)
      (fun i => MvPolynomial.map (D.map (IsFiltered.leftToMax j₁ j₂)).hom (q₁ i)), ?_⟩
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]; rw [map_ι_map, h₂]
    · simp only [Fin.cons_succ]; rw [map_ι_map, h₁]
end LateralTheory.E.SpreadPf.Lift
