-- Prove2me | solution 1 for LateralTheory.E.DiagonalComparison.etale_chains_degree_zero_inclusion_factors_through_cech_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:53:03.834658+00:00
-- url     : https://prove2.me/submissions/6454924d-08d2-4730-a13a-5fa28d0d1346

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_1c.hex_45.Def_Development_EtaleCohomology_EtaleSheaves_DiagonalComparison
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.DiagonalComparison
namespace LateralTheory.E.DiagonalComparison
theorem _root_.solution {R : Type} [CommRing R] {Y X : Scheme.{0}} (f : Y ⟶ X) :
    (HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).map (inv (((chains R).map (diag f)).f 0)) ≫
      LateralTheory.E.LeafSSCut.incl0 ((chains R).obj (sch.obj Y)) ≫ (chains R).map (diag f) =
    LateralTheory.E.LeafSSCut.incl0 ((chains R).obj (cech f)) := by
  apply HomologicalComplex.from_single_hom_ext
  simp [LateralTheory.E.LeafSSCut.incl0, HomologicalComplex.mkHomFromSingle_f, HomologicalComplex.single_map_f_self]
end LateralTheory.E.DiagonalComparison
