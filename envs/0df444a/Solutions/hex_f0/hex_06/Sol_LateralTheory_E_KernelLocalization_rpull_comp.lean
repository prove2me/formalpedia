-- Prove2me | solution 1 for LateralTheory.E.KernelLocalization.rpull_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:39:28.271477+00:00
-- url     : https://prove2.me/submissions/463b1506-99b2-4d00-8928-7d0b159cd415

import Definitions.hex_85.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostCut
import Definitions.hex_51.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_KernelLocalization_RangeOfBd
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CochainComplex CochainComplex.HomComplex LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.KernelLocalization
variable (R : Type) [CommRing R] (F : Shv R)
namespace LateralTheory.E.KernelLocalization
theorem _root_.solution {U E U' E' U'' E'' : Spc} (f : U ⟶ E) (f' : U' ⟶ E') (f'' : U'' ⟶ E'') (u : U' ⟶ U) (e : E' ⟶ E)
    (comm : f' ≫ e = u ≫ f) (u' : U'' ⟶ U') (e' : E'' ⟶ E') (comm' : f'' ≫ e' = u' ≫ f') (u2 : U'' ⟶ U) (e2 : E'' ⟶ E)
    (comm2 : f'' ≫ e2 = u2 ≫ f) (hu : u2 = u' ≫ u) (he : e2 = e' ≫ e) (n : ℤ) (z : Hrel R f F n) :
    rpull R f f'' u2 e2 comm2 F n z = rpull R f' f'' u' e' comm' F n (rpull R f f' u e comm F n z) := by
  subst hu he
  have key : rmap R f f'' (u' ≫ u) (e' ≫ e) comm2 = rmap R f' f'' u' e' comm' ≫ rmap R f f' u e comm := by
    simp only [rmap, Functor.map_comp]
    exact mappingCone.map_comp ..
  obtain ⟨z, rfl⟩ := z.mk_surjective
  refine congrArg CohomologyClass.mk (Cocycle.ext ?_)
  simp [zcomp, key, Cochain.ofHom_comp]
end LateralTheory.E.KernelLocalization
