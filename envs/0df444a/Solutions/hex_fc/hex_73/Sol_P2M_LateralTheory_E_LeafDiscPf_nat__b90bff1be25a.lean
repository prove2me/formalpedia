-- Prove2me | solution 1 for P2M_LateralTheory_E_LeafDiscPf_nat__b90bff1be25a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:11:50.420343+00:00
-- url     : https://prove2.me/submissions/64dc0317-ecf8-427c-9b05-97b53dd44d43

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_b8.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_LeafDiscPf
import Theorems.hex_c2.hex_5f.Thm_LateralTheory_E_LeafDiscPf_chainsMap_degreeZero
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC HomologicalComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafDiscPf
variable (R : Type) [CommRing R]
namespace LateralTheory.E.LeafDiscPf
theorem _root_.solution {P Q : PSh} (g : P ⟶ Q) :
    (HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).map ((free R).map g) ≫ ι R Q =
      ι R P ≫ (chains R).map (disc.map g) := by
  apply HomologicalComplex.from_single_hom_ext
  simp [ι, e0, mkHomFromSingle_f, chainsMap_degreeZero, single_map_f_self]
end LateralTheory.E.LeafDiscPf
