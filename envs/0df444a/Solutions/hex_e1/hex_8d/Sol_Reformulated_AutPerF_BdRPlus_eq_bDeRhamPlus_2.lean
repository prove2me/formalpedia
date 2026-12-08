-- Prove2me | solution 2 for Reformulated.AutPerF.BdRPlus.eq_bDeRhamPlus
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:51:55.464609+00:00
-- url     : https://prove2.me/submissions/e04c8ffe-3c87-47e3-874b-9f4b03c79092

import Mathlib
import Definitions.hex_40.hex_76.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_SpanNatCastLeComap
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open scoped Nat
open Reformulated Reformulated.AutPerF
universe u v w
variable (p : ℕ) [Fact p.Prime]
variable (R : Type u) [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
open Reformulated.AutPerF.BdRPlus
theorem solution : BdRPlus p R = BDeRhamPlus R p := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
