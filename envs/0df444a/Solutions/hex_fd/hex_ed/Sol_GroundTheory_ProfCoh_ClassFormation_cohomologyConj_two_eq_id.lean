-- Prove2me | solution 1 for GroundTheory.ProfCoh.ClassFormation.cohomologyConj_two_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:30:51.820298+00:00
-- url     : https://prove2.me/submissions/a48be027-ca83-4fe7-8f93-6ea8e516b971

import Theorems.hex_22.hex_55.Thm_GroundTheory_ProfCoh_relIndex_ne_zero_of_isOpen
import Theorems.hex_df.hex_da.Thm_GroundTheory_ProfCoh_ClassFormation_inv_injective
import Theorems.hex_78.hex_e9.Thm_GroundTheory_ProfCoh_ClassFormation_exists_inv_eq
import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_6a.hex_fa.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_SubsingletonCohomologyOneGalUnitsSubgroupOf
import Theorems.hex_98.hex_5d.Thm_GroundTheory_ProfCoh_cohomologyRes_subgroupOf_surjective
import Theorems.hex_3e.hex_64.Thm_GroundTheory_ProfCoh_cohomologyRes_comp_cohomologyConj
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
namespace GroundTheory.ProfCoh
open CategoryTheory
universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace QZ
private theorem p2mMkNsmul (n : ℕ) (q : ℚ) : mk (n • q) = n • mk q := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, mk_add, ih, succ_nsmul]
private theorem p2mExistsNsmul {n : ℕ} (hn : n ≠ 0) (x : QZ) : ∃ y : QZ, n • y = x := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (toAddCircle x)
  refine ⟨mk (r / n), ?_⟩
  rw [← p2mMkNsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn)]
  change toAddCircle.symm (r : AddCircle (1 : ℚ)) = x
  rw [show ((r : AddCircle (1 : ℚ))) = toAddCircle x from hr]
  exact toAddCircle.symm_apply_apply x
end QZ
namespace PreClassFormation

variable [CompactSpace G] {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U)


omit [CompactSpace G] in
private theorem p2mResEqOfInv (hVinj : Function.Injective (F.inv V)) {x : H2Open C V}
    {y : H2Open C U} (hy : (V : Subgroup G).relIndex U • F.inv U y = F.inv V x) :
    (cohomologyResLE C (show (V : Subgroup G) ≤ U from hVU) 2).hom y = x :=
  hVinj (by rw [F.inv_res U V hVU y, hy])


end PreClassFormation
namespace ClassFormation

variable [CompactSpace G] {C : Rep.{u} k G} [IsDiscreteRep C] (F : ClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U)

include F in

private theorem p2mResSurjective :
    Function.Surjective (cohomologyResLE C (show (V : Subgroup G) ≤ U from hVU) 2).hom := by
  intro x
  obtain ⟨q, hq⟩ := QZ.p2mExistsNsmul (relIndex_ne_zero_of_isOpen V.isOpen (U : Subgroup G))
    (F.inv V x)
  obtain ⟨y, rfl⟩ := F.exists_inv_eq U q
  exact ⟨y, F.toPreClassFormation.p2mResEqOfInv hVU (F.inv_injective V) hq⟩


end ClassFormation
end GroundTheory.ProfCoh
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {C : Rep.{u} k G} [IsDiscreteRep C]
namespace GroundTheory.ProfCoh
namespace ClassFormation
theorem _root_.solution (F : ClassFormation C) {U V : OpenSubgroup G}
    (h : V ≤ U) [((V : Subgroup G).subgroupOf (U : Subgroup G)).Normal] (g : (U : Subgroup G)) :
    cohomologyConj (Rep.res (U : Subgroup G).subtype C) ((V : Subgroup G).subgroupOf U) 2 g = 𝟙 _ := by
  letI : CompactSpace (U : Subgroup G) := isCompact_iff_compactSpace.mp U.isClosed.isCompact
  refine ModuleCat.hom_ext (LinearMap.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := cohomologyRes_subgroupOf_surjective h 2 (F.p2mResSurjective h) y
  exact congrArg (fun φ => φ.hom x) (cohomologyRes_comp_cohomologyConj (Rep.res (U : Subgroup G).subtype C)
    ((V : Subgroup G).subgroupOf U) 2 g)
end ClassFormation
end GroundTheory.ProfCoh
