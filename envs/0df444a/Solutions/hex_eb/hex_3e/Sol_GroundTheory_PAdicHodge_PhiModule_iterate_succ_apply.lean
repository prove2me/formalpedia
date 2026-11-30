-- Prove2me | solution 1 for GroundTheory.PAdicHodge.PhiModule.iterate_succ_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:45:21.72897+00:00
-- url     : https://prove2.me/submissions/2bddb2fb-27d5-456f-a191-723ec2c497ee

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
variable (v : UnitOrd R φ) [Nontrivial R]
variable [Module.Free R M] [Module.Finite R M]
namespace GroundTheory.PAdicHodge.PhiModule
theorem _root_.solution (Φ : M →ₛₗ[φ] M) (d : ℕ) (x : M) :
    iterate Φ (d + 1) x = Φ (iterate Φ d x) := Function.iterate_succ_apply' _ _ _
end GroundTheory.PAdicHodge.PhiModule
