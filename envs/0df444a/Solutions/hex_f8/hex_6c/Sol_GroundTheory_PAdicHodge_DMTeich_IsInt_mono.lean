-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.IsInt.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:24:20.904536+00:00
-- url     : https://prove2.me/submissions/b0f040ca-e1c3-44e2-a02c-64d8a4ea32dd

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
namespace GroundTheory.PAdicHodge.DMTeich
namespace IsInt
theorem _root_.solution {n m : ℤ} {a : T.B} (h : m ≤ n) (ha : IsInt U n a) : IsInt U m a := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨t, ht⟩ : ∃ t : ℕ, n = m + t := ⟨(n - m).toNat, by omega⟩
  refine ⟨U.ϖ0 ^ t * x, ?_⟩
  rw [ht, zpow_add₀ U.ϖ_ne_zero, map_mul, map_pow, algebraMap_ϖ0, zpow_natCast]
  ring
end IsInt
end GroundTheory.PAdicHodge.DMTeich
