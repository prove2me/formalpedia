-- Prove2me | solution 1 for LateralTheory.E.StepKPf.ChasePf.Chase_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:10:21.183139+00:00
-- url     : https://prove2.me/submissions/0c232d33-ba76-4215-9eea-ea05d06380b2

import Definitions.hex_aa.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction
import Definitions.hex_01.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_KummerInduction_StepKOf
import Theorems.hex_48.hex_71.Thm_LateralTheory_E_StepKPf_ChasePf_kerU
import Theorems.hex_9f.hex_e0.Thm_LateralTheory_E_StepKPf_ChasePf_stab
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.ContStepPf LateralTheory.E.StepKPf
open LateralTheory LateralTheory.E LateralTheory.E.StepKPf LateralTheory.E.StepKPf.ChasePf
variable {J : Type} [SmallCategory J]
namespace LateralTheory.E.StepKPf.ChasePf
theorem _root_.solution (hB : ChaseB) : DiagramChase₂ := by
  intro h hmv q J _ _ D c hc j0 X e U V hUV rU rV rW n i k f y hy
  obtain ⟨l1, a, ha⟩ := kerU rU f y hy
  obtain ⟨l2, b, hb⟩ := kerU rV f y hy
  let p := IsCofiltered.minToLeft l1 l2
  let r := IsCofiltered.minToRight l1 l2
  let m := IsCofiltered.eqHom (p ≫ a) (r ≫ b)
  have hm : m ≫ p ≫ a = m ≫ r ≫ b := IsCofiltered.eq_condition _ _
  let g := m ≫ p ≫ a
  have hU := stab D e U f y a (m ≫ p) g (by simp only [g, Category.assoc]) ha
  have hV := stab D e V f y b (m ≫ r) g (by simp only [g, Category.assoc]; exact hm) hb
  have hy' : pull _ (sch.map (c.π.app _)) _ _ (pull _ (sch.map (D.map g)) _ _ y) = 0 := by
    rw [← pull_comp, ← Functor.map_comp, c.w]; exact hy
  obtain ⟨l, g', hg'⟩ := hB h hmv q D c hc j0 X e U V hUV rU rV rW n i _ (g ≫ f) _ hy' hU hV
  exact ⟨l, g' ≫ g, by rw [D.map_comp, Functor.map_comp, pull_comp]; exact hg'⟩
end LateralTheory.E.StepKPf.ChasePf
