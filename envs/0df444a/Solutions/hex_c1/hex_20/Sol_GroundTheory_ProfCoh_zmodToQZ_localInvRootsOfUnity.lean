-- Prove2me | solution 1 for GroundTheory.ProfCoh.zmodToQZ_localInvRootsOfUnity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:03:06.318487+00:00
-- url     : https://prove2.me/submissions/3e4d850b-cd11-4153-a3d0-860b2acc6ad5

import Mathlib
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_3c.hex_35.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_InjectiveCohomologyMapKummerSeqOpenFTwo
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.InjectiveKummerSupport
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable (K Ksep : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {n : ℕ}
attribute [local irreducible] localClassFormationOfIsSepClosure
variable {K Ksep}
namespace GroundTheory.ProfCoh
theorem _root_.solution (hn : (n : K) ≠ 0) (U : OpenSubgroup Gal(Ksep/K))
    (x : cohomology (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep n)) 2) :
    zmodToQZ n (localInvRootsOfUnity hn U x) = rootsOfUnityInv n U x := by
  have : NeZero n := ⟨by rintro rfl; exact hn Nat.cast_zero⟩
  set w := AddEquiv.addSubgroupCongr (range_rootsOfUnityInv hn U)
    (AddMonoidHom.ofInjective (rootsOfUnityInv_injective hn U) x) with hw
  have h1 : (w : QZ) = rootsOfUnityInv n U x :=
    AddMonoidHom.ofInjective_apply (rootsOfUnityInv_injective hn U) (x := x)
  have h2 := AddMonoidHom.ofInjective_apply (zmodToQZ_injective (n := n))
    (x := (AddMonoidHom.ofInjective (zmodToQZ_injective (n := n))).symm w)
  rw [AddEquiv.apply_symm_apply] at h2
  exact h2.symm.trans h1
end GroundTheory.ProfCoh
