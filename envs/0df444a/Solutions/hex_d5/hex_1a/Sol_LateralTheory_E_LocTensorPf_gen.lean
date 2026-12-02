-- Prove2me | solution 1 for LateralTheory.E.LocTensorPf.gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:43:30.273536+00:00
-- url     : https://prove2.me/submissions/5708cb8e-18e2-4426-ab47-a9fd635e155b

import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Definitions.hex_24.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LocTensorPf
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocTensorPf
namespace LateralTheory.E.LocTensorPf
theorem _root_.solution {A X B Z : CommRingCat.{0}} {x : A ⟶ X} {b : A ⟶ B} {u : X ⟶ Z} {v : B ⟶ Z} (hp : IsPushout x b u v)
    (z : Z) : z ∈ Subring.closure (Set.range u.hom ∪ Set.range v.hom) := by
  set T := Subring.closure (Set.range u.hom ∪ Set.range v.hom)
  let u' : X ⟶ CommRingCat.of T := CommRingCat.ofHom (u.hom.codRestrict T
    (fun y => Subring.subset_closure (Or.inl ⟨y, rfl⟩)))
  let v' : B ⟶ CommRingCat.of T := CommRingCat.ofHom (v.hom.codRestrict T
    (fun y => Subring.subset_closure (Or.inr ⟨y, rfl⟩)))
  let ι : CommRingCat.of T ⟶ Z := CommRingCat.ofHom T.subtype
  have hw : x ≫ u' = b ≫ v' := by
    ext a
    have := congrArg (fun f => f.hom a) hp.w
    simpa [u', v'] using this
  let s := hp.desc u' v' hw
  have hs : s ≫ ι = 𝟙 Z := by
    apply hp.hom_ext
    · rw [← Category.assoc, hp.inl_desc]; ext y; rfl
    · rw [← Category.assoc, hp.inr_desc]; ext y; rfl
  have : z = ι.hom (s.hom z) := by
    have := congrArg (fun f => f.hom z) hs; simpa using this.symm
  rw [this]; exact (s.hom z).2
end LateralTheory.E.LocTensorPf
