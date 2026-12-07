-- Prove2me | solution 2 for GroundTheory.Automorphic.RestrictedTensor.winOp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:48.311231+00:00
-- url     : https://prove2.me/submissions/73ed2464-1603-4fe6-8c4a-1ad83f159ee1

import Mathlib
import Definitions.hex_f4.hex_c5.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Operators
import Definitions.hex_76.hex_db.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GenWindow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.RestrictedTensor
open Module Set
variable {M : Type*} [Monoid M] {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W]
variable (ρ : Representation ℂ M V)
variable {ρ} {e : End ℂ V}
theorem solution (m : M) (x : LinearMap.range e) : (winOp ρ e m x : V) = e (ρ m x) := by 
  rfl
