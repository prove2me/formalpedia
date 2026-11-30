-- Prove2me | solution 1 for GroundTheory.ProfCoh.eq_zero_of_coprime_nsmul_of_pow_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:56:30.174382+00:00
-- url     : https://prove2.me/submissions/9e644c19-8ddb-497d-83fd-262d03e8c580

import Mathlib
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_9b.hex_bb.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_EqZeroOfCohomologyInflThreeEqZero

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
open CategoryTheory Limits
universe u
namespace GroundTheory.ProfCoh
theorem _root_.solution {M : Type*} [AddCommGroup M] {ℓ m j : ℕ}
    (hm : m.Coprime ℓ) {x : M} (h1 : m • x = 0) (h2 : ℓ ^ j • x = 0) : x = 0 := by
  have hd : addOrderOf x ∣ Nat.gcd m (ℓ ^ j) :=
    Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h1) (addOrderOf_dvd_of_nsmul_eq_zero h2)
  rw [Nat.Coprime.gcd_eq_one (hm.pow_right j), Nat.dvd_one] at hd
  exact AddMonoid.addOrderOf_eq_one_iff.1 hd
end GroundTheory.ProfCoh
