-- Prove2me | solution 3 for GlobalTheory.AwayOrb.Cpt.continuous_sim
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:49:32.495171+00:00
-- url     : https://prove2.me/submissions/040cffb3-0a2b-43b6-ba62-c81fda68778c

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordL
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHodgeLatticeGermSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.AwayOrb
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.AwayOrb GlobalTheory.AwayOrb.Cpt
open scoped RestrictedProduct
variable {p : ℕ} [Fact p.Prime]
theorem solution (G : HTGroup p) :
    Continuous fun x : G.GAf => (((x : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).2 : (AfP p)ˣ) : AfP p) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold AfP; first | fun_prop | continuity | measurability | simp_all | aesop)
