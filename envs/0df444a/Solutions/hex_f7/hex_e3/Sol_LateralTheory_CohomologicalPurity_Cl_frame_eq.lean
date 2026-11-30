-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.frame_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:49:05.706169+00:00
-- url     : https://prove2.me/submissions/e110032f-482f-43ce-ab40-e26bc25a5d2e

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Theorems.hex_60.hex_fc.Thm_LateralTheory_CohomologicalPurity_Cl_pull_pull
import Theorems.hex_bd.hex_66.Thm_LateralTheory_CohomologicalPurity_Cl_agree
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
attribute [instance] Frame.cr
variable {d q : ℕ}
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution [NeZero q] (hT : IsThom d (thom d)) (hC : LeafCmp) (hO : LeafOff) {P : SP d}
    (hq : IsUnit (q : Γ(P.X, ⊤))) {c} (hc : Fund q P c) (F : Frame P) (hS : Sep q (off F.B F.I) (2 * d) d) :
    F.pl q c = F.th q := by
  refine sub_eq_zero.1 (hS _ fun y hy => ?_)
  rw [hO] at hy
  obtain ⟨F₀, h₀, hy₀, e₀⟩ := hc (F.w y) hy
  obtain ⟨t, u, h, e, hyt, ht⟩ := agree hT hC hq F F₀ h₀ y hy₀
  refine ⟨t, hyt, ?_⟩
  have hle : t.V ≤ (u ≫ F₀.w) ⁻¹ᵁ P.U := fun a ha => by simpa using F₀.h (h ha)
  rw [map_sub, ht, ← e₀, sub_eq_zero]
  exact (pull_pull _ _ e _ _ _ _ _ hle _ _ c).trans (pull_pull _ _ rfl _ _ _ _ _ hle _ _ c).symm
end LateralTheory.CohomologicalPurity.Cl
