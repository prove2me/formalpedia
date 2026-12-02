-- Prove2me | solution 1 for LateralTheory.E.LocTensorPf.nontriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:40:17.258308+00:00
-- url     : https://prove2.me/submissions/e9361638-cbe2-45d7-956f-fc3f6769e551

import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Definitions.hex_24.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LocTensorPf
import Theorems.hex_48.hex_1b.Thm_LateralTheory_E_LocTensorPf_locHom_of_int
import Theorems.hex_cb.hex_fa.Thm_LateralTheory_E_LocTensorPf_resInt
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp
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
open IsLocalRing
namespace LateralTheory.E.LocTensorPf
theorem _root_.solution {A X B Z : CommRingCat.{0}} (x : A ⟶ X) (b : A ⟶ B) (u : X ⟶ Z) (v : B ⟶ Z) (hp : IsPushout x b u v)
    [IsLocalRing A] [IsLocalRing X] [IsLocalRing B] (hx : IsLocalHom x.hom) (hb : b.hom.IsIntegral) : Nontrivial Z := by
  have : IsLocalHom b.hom := locHom_of_int b.hom hb
  let K := AlgebraicClosure (ResidueField X)
  let e : ResidueField A →+* K := (algebraMap (ResidueField X) K).comp (ResidueField.map x.hom)
  let _ : Algebra (ResidueField A) K := e.toAlgebra
  let _ : Algebra (ResidueField A) (ResidueField B) := (ResidueField.map b.hom).toAlgebra
  have : Algebra.IsIntegral (ResidueField A) (ResidueField B) := ⟨resInt b.hom hb⟩
  have : Algebra.IsAlgebraic (ResidueField A) (ResidueField B) := inferInstance
  let l : ResidueField B →ₐ[ResidueField A] K := IsAlgClosed.lift
  let f : X →+* K := (algebraMap (ResidueField X) K).comp (residue X)
  let g : B →+* K := l.toRingHom.comp (residue B)
  have hw : x ≫ CommRingCat.ofHom f = b ≫ CommRingCat.ofHom g := by
    ext a
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, f, g]
    rw [← ResidueField.map_residue x.hom, ← ResidueField.map_residue b.hom]
    have := l.commutes (residue A a)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [show (ResidueField.map b.hom) (residue A a) = algebraMap (ResidueField A) (ResidueField B) (residue A a) from rfl, this]
    rfl
  let d : Z ⟶ CommRingCat.of K := hp.desc (CommRingCat.ofHom f) (CommRingCat.ofHom g) hw
  exact d.hom.domain_nontrivial
end LateralTheory.E.LocTensorPf
