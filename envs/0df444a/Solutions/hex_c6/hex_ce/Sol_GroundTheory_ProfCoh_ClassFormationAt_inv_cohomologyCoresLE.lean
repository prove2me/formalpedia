-- Prove2me | solution 1 for GroundTheory.ProfCoh.ClassFormationAt.inv_cohomologyCoresLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:39:41.038126+00:00
-- url     : https://prove2.me/submissions/adb9089e-c666-4025-bd56-36eb496971c4

import Mathlib
import Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
import Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
import Definitions.hex_b2.hex_08.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Corestriction
import Theorems.hex_ae.hex_88.Thm_GroundTheory_ProfCoh_QZ_exists_nsmul_eq
import Theorems.hex_d2.hex_10.Thm_GroundTheory_ProfCoh_PreClassFormation_inv_cohomologyCoresLE_of
import Theorems.hex_df.hex_da.Thm_GroundTheory_ProfCoh_ClassFormation_inv_injective
import Theorems.hex_9f.hex_03.Thm_GroundTheory_ProfCoh_QZ_mem_of_nsmul_eq_zero
import Theorems.hex_22.hex_55.Thm_GroundTheory_ProfCoh_relIndex_ne_zero_of_isOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open GroundTheory.ProfCoh.ClassFormationAt
variable [CompactSpace G] {P : Set Nat.Primes} {C : Rep.{u} k G} [IsDiscreteRep C]
  (F : ClassFormationAt P C) {U V : OpenSubgroup G} (hVU : V ≤ U)
namespace GroundTheory.ProfCoh.ClassFormationAt
theorem _root_.solution
    (hP : ∀ p : Nat.Primes, (p : ℕ) ∣ (V : Subgroup G).relIndex U → p ∈ P) (x : H2Open C V)
    {n : ℕ} (hn : n ≠ 0) (hnP : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ P) (hx : n • F.inv V x = 0) :
    F.inv U ((cohomologyCoresLE C hVU 2).hom x) = F.inv V x := by
  have hi : (V : Subgroup G).relIndex U ≠ 0 := relIndex_ne_zero_of_isOpen V.isOpen _
  obtain ⟨q, hq⟩ := QZ.exists_nsmul_eq hi (F.inv V x)
  have hmem : q ∈ (F.inv U).range := by
    refine QZ.mem_of_nsmul_eq_zero P (F.inv U).range (F.primaryComponent_le_range U)
      (n * (V : Subgroup G).relIndex U) (Nat.mul_ne_zero hn hi) (fun p hp => ?_) q ?_
    · rcases (Nat.Prime.dvd_mul p.2).1 hp with h | h
      · exact hnP p h
      · exact hP p h
    · rw [mul_smul, hq, hx]
  obtain ⟨y, rfl⟩ := (AddMonoidHom.mem_range).1 hmem
  exact F.toPreClassFormation.inv_cohomologyCoresLE_of hVU (F.inv_injective V) ⟨y, hq⟩
end GroundTheory.ProfCoh.ClassFormationAt
