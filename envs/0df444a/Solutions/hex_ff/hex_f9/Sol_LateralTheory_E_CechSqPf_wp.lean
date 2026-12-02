-- Prove2me | solution 1 for LateralTheory.E.CechSqPf.wp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:27:19.544584+00:00
-- url     : https://prove2.me/submissions/7be22a63-5ad7-4537-b514-36e24ca7a2e4

import Definitions.hex_b1.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_CechSqPf
import Definitions.hex_40.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_IntegralSurjectiveRingCechAugmentationEtaleEqv
import Theorems.hex_0e.hex_34.Thm_P2M_LateralTheory_E_CechSqPf__d_e657dadba688
import Theorems.hex_a9.hex_a9.Thm_LateralTheory_E_CechSqPf_hd
import Theorems.hex_ed.hex_50.Thm_P2M_LateralTheory_E_CechSqPf__d_assoc_822084d6e566
import Theorems.hex_3d.hex_ad.Thm_LateralTheory_E_CechSqPf_hd_assoc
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
theorem _root_.solution {C D : CommRingCat.{0}} (g : C ⟶ D) (k : ℕ) :
    IsPushout (WidePushout.head (fun _ : Fin (k + 1) => g)) g (up g k)
      (WidePushout.ι (fun _ : Fin (k + 2) => g) (Fin.last _)) := by
  have hw : WidePushout.head (fun _ : Fin (k + 1) => g) ≫ up g k =
      g ≫ WidePushout.ι (fun _ : Fin (k + 2) => g) (Fin.last _) := by
    simp [up, hd, ar]
  refine IsPushout.of_isColimit' ⟨hw⟩ (PushoutCocone.IsColimit.mk _
    (fun s => WidePushout.desc (g ≫ s.inr)
      (fun i => Fin.lastCases s.inr (fun i => WidePushout.ι (fun _ : Fin (k + 1) => g) i ≫ s.inl) i)
      (fun i => by
        induction i using Fin.lastCases with
        | last => simp
        | cast i =>
          simp only [Fin.lastCases_castSucc]
          rw [← Category.assoc, ar]
          exact s.condition)) ?_ ?_ ?_)
  · intro s
    apply WidePushout.hom_ext
    · intro j
      simp [up, ιd, ιd_assoc, hd, hd_assoc]
    · simp [up, ιd, ιd_assoc, hd, hd_assoc]
      exact s.condition.symm
  · intro s
    simp [ιd]
  · intro s m h1 h2
    apply WidePushout.hom_ext
    · intro j
      induction j using Fin.lastCases with
      | last => simpa [ιd] using h2
      | cast i =>
        simp only [WidePushout.ι_desc, Fin.lastCases_castSucc]
        rw [← h1]
        simp [up, ιd, ιd_assoc]
    · simp only [WidePushout.head_desc]
      rw [← h2, ← Category.assoc]
      exact congrArg (· ≫ m) (WidePushout.arrow_ι (fun _ : Fin (k + 2) => g) (Fin.last _)).symm
end LateralTheory.E.CechSqPf
