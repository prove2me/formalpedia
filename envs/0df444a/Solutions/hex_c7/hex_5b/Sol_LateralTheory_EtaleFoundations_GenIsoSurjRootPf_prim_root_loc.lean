-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.GenIsoSurjRootPf.prim_root_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:59:48.809662+00:00
-- url     : https://prove2.me/submissions/3286a91c-dc05-40fb-8a25-aa7d23180bc9

import Definitions.hex_5a.hex_1e.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistLocalGenerationAndRootCompatOfPart
import Definitions.hex_8d.hex_b0.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistGeneratorRestrictionAndRootChangeH
import Theorems.hex_5d.hex_a2.Thm_LateralTheory_EtaleFoundations_GenIsoSurjRootPf_alg_prim_pow
import Theorems.hex_13.hex_69.Thm_LateralTheory_EtaleFoundations_GenIsoSurjRootPf_unit_res
import Theorems.hex_4e.hex_f0.Thm_LateralTheory_EtaleFoundations_GenIsoSurjRootPf_loc_of_points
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.GenIsoSurjRootPf
namespace LateralTheory.EtaleFoundations.GenIsoSurjRootPf
theorem _root_.solution : LateralTheory.EtaleFoundations.EtalePrimitiveRootsLocallyPowersOfEachOther := by
  intro q _ U ζ ξ
  have hq : IsUnit (q : Γ(U, ⊤)) := ζ.2.1
  refine loc_of_points _ ?_ fun x => ?_
  · rintro V W g k ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rw [Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, ha, map_pow]
  · obtain ⟨a, s, hs, hd⟩ := alg_prim_pow q hq ζ.1 ξ.1 ζ.2.2 ξ.2.2 (U.Γevaluation x).hom
    refine ⟨s, (U.evaluation_ne_zero_iff_mem_basicOpen x (show x ∈ (⊤ : U.Opens) from trivial) s).1 hs, a, ?_⟩
    have hu : IsUnit ((U.basicOpen s).ι.appTop.hom s) := unit_res s _ _ (by simp)
    have h0 := congrArg (U.basicOpen s).ι.appTop.hom hd
    rw [map_mul, map_zero, map_sub, map_pow] at h0
    exact sub_eq_zero.1 ((hu.mul_right_eq_zero).1 h0)
end LateralTheory.EtaleFoundations.GenIsoSurjRootPf
