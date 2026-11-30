-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.unit_form_lt_false
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:33:35.711832+00:00
-- url     : https://prove2.me/submissions/088b9499-76d9-440f-9aab-d0547ebf7bd4

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_f6.hex_0f.Thm_P2M_GroundTheory_PAdicHodge_DMTeich_FixedUnif_red__0_0dceb3bdc278
import Theorems.hex_48.hex_a1.Thm_GroundTheory_PAdicHodge_DMTeich_unit_red_ne_zero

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
theorem _root_.solution {n m : ℤ} (h : n < m) (u u' : Γˣ)
    (he : U.ϖ ^ n * algebraMap Γ T.B u = U.ϖ ^ m * algebraMap Γ T.B u') : False := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, m = n + t := ⟨(m - n).toNat, by omega⟩
  have ht0 : 0 < t := by omega
  rw [ht, zpow_add₀ U.ϖ_ne_zero, mul_assoc] at he
  have he' := mul_left_cancel₀ (zpow_ne_zero n U.ϖ_ne_zero) he
  rw [zpow_natCast, ← algebraMap_ϖ0, ← map_pow, ← map_mul] at he'
  have := T.algebraMap_injective he'
  have h0 := unit_red_ne_zero (T := T) u
  rw [this, map_mul, map_pow, U.red_ϖ0, zero_pow ht0.ne', zero_mul] at h0
  exact h0 rfl
end GroundTheory.PAdicHodge.DMTeich
