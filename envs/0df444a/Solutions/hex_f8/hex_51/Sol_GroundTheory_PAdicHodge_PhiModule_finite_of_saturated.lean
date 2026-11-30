-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.finite_of_saturated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:34:39.787122+00:00
-- url     : https://prove2.me/submissions/cd76adba-c669-4060-840e-3a60b362d154

import Mathlib
import Definitions.hex_d4.hex_80.Def_GroundTheory_PAdicHodge_SlopePhiModule
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Definitions.hex_43.hex_88.Def_GroundTheory_PAdicHodge_SlopePhiSub
import Theorems.hex_69.hex_1a.Thm_GroundTheory_PAdicHodge_finite_of_isTorsionFree_quotient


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
variable [IsDomain R] [IsBezout R] [Module.Free R M] [Module.Finite R M]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution (N : Submodule R M) [Module.IsTorsionFree R (M ⧸ N)] :
    Module.Finite R N :=
  finite_of_isTorsionFree_quotient N
end GroundTheory.PAdicHodge.PhiModule
