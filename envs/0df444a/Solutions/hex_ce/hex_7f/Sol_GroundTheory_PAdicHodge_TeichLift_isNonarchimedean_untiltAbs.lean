-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.isNonarchimedean_untiltAbs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:45:39.063384+00:00
-- url     : https://prove2.me/submissions/8514971d-956a-422b-9661-0e67f6a63418

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_62.hex_bb.Def_GroundTheory_PAdicHodge_ExtRobbaUntilt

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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ξ : T.int}
variable (hξ : T.IsPrimOne ξ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (x y : T.UntiltFrac hξ) :
    T.untiltAbs hξ (x + y) ≤ max (T.untiltAbs hξ x) (T.untiltAbs hξ y) := by
  show T.untiltAbsFun hξ (x + y) ≤ max (T.untiltAbsFun hξ x) (T.untiltAbsFun hξ y)
  rw [← T.fracRep_spec hξ x, ← T.fracRep_spec hξ y, ← IsLocalization.mk'_add,
    untiltAbsFun_mk', untiltAbsFun_mk', untiltAbsFun_mk']
  set a := (T.fracRep hξ x).1
  set b := (T.fracRep hξ x).2
  set a' := (T.fracRep hξ y).1
  set b' := (T.fracRep hξ y).2
  have hb := T.untiltNorm_pos_of_nonZeroDivisors hξ b.2
  have hb' := T.untiltNorm_pos_of_nonZeroDivisors hξ b'.2
  rw [Submonoid.coe_mul, untiltNorm_mul]
  have h1 := T.untiltNorm_add_le hξ (a * (b' : T.Untilt ξ)) (a' * (b : T.Untilt ξ))
  rw [untiltNorm_mul, untiltNorm_mul] at h1
  rw [div_le_iff₀ (mul_pos hb hb')]
  refine h1.trans (le_of_eq ?_)
  rw [max_mul_of_nonneg _ _ (mul_pos hb hb').le]
  congr 1 <;> field_simp
end GroundTheory.PAdicHodge.TeichLift
