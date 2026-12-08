-- Prove2me | solution 3 for NRR.NiceMV.continuous_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:32:48.576193+00:00
-- url     : https://prove2.me/submissions/eacb6267-5d02-4431-a74e-964647160676

import Definitions.hex_ba.hex_7b.Def_NRR_Multivalued_SignedInterval
import Definitions.hex_9b.hex_0c.Def_NRR_Multivalued_Nice
set_option autoImplicit true
open NRR
variable {X : Type*} [TopologicalSpace X]
open NRR.NiceMV
theorem solution
    (φ : NiceMV X) :
    Continuous fun z : X × SignedInterval =>
      φ.eval z.1 z.2 := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold SignedInterval; try unfold eval; first | fun_prop | continuity | measurability | simp_all | aesop)
