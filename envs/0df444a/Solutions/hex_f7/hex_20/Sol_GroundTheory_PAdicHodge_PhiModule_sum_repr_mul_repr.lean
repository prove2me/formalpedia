-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.sum_repr_mul_repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:45:39.293699+00:00
-- url     : https://prove2.me/submissions/6eb4f9b7-2dbe-42d2-ba2c-485c2cca671a

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule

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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.PhiModule
open Matrix Module
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R] {φ : R →+* R}
variable {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution (b b' : Basis ι R M) (y : M) (i : ι) :
    ∑ k, b.repr (b' k) i * b'.repr y k = b.repr y i := by
  have := congrArg (fun z => b.repr z i) (b'.sum_repr y)
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul] at this
  rw [← this]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
end GroundTheory.PAdicHodge.PhiModule
