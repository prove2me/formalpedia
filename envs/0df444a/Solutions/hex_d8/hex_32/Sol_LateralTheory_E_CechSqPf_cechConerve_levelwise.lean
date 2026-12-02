-- Prove2me | solution 1 for LateralTheory.E.CechSqPf.cechConerve_levelwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:28:46.586166+00:00
-- url     : https://prove2.me/submissions/fb3234fd-9880-42c8-a5e0-406865552ed0

import Definitions.hex_b1.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_CechSqPf
import Definitions.hex_40.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_IntegralSurjectiveRingCechAugmentationEtaleEqv
import Theorems.hex_a9.hex_a9.Thm_LateralTheory_E_CechSqPf_hd
import Theorems.hex_ff.hex_f9.Thm_LateralTheory_E_CechSqPf_wp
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescIntPf LateralTheory.E.CechSqPf
open LateralTheory LateralTheory.E LateralTheory.E.CechSqPf
namespace LateralTheory.E.CechSqPf
theorem _root_.solution : LevelP := by
  intro A P hP C D c g hCc hDc
  have Q : ∀ k : ℕ, P _ (c ≫ WidePushout.head (fun _ : Fin (k + 1) => g)) := by
    intro k
    induction k with
    | zero =>
      have hsq : IsPushout g (𝟙 C) (WidePushout.ι (fun _ : Fin 1 => g) 0) (WidePushout.head (fun _ : Fin 1 => g)) := by
        have : IsIso (WidePushout.ι (fun _ : Fin 1 => g) 0) := (lev0Iso g).isIso_hom
        exact IsPushout.of_vert_isIso ⟨(WidePushout.arrow_ι (fun _ : Fin 1 => g) 0).trans (Category.id_comp _).symm⟩
      have := hP c g (𝟙 C) _ _ hsq hCc hDc (by simpa using hCc)
      rw [WidePushout.arrow_ι (fun _ : Fin 1 => g) 0] at this
      exact this
    | succ k ih =>
      have := hP c _ g _ _ (wp g k) hCc ih hDc
      have e : WidePushout.head (fun _ : Fin (k + 1) => g) ≫ up g k = WidePushout.head (fun _ : Fin (k + 2) => g) :=
        hd g _ _ _
      rw [e] at this
      exact this
  intro n
  exact Q n.len
end LateralTheory.E.CechSqPf
