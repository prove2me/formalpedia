-- Prove2me | solution 3 for Claim.zeta_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:49:03.771018+00:00
-- url     : https://prove2.me/submissions/62b14a0a-2a0e-4c0d-b435-39503f08e72f

import Definitions.hex_ba.hex_26.Def_Development_AutomorphicArithmetic_CharacterBoxes_HalfPlane
import Definitions.hex_d4.hex_f2.Def_Development_AutomorphicArithmetic_CharacterBoxes_ClaimStrip
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
open Claim
theorem solution : Zeta ↔ RiemannHypothesis := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Zeta; try unfold RiemannHypothesis; first | tauto | simp_all | grind | aesop)
