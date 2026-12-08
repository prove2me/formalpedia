-- Prove2me | solution 3 for Reformulated.AutPerF.Bcris.mem_fil_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:28.406316+00:00
-- url     : https://prove2.me/submissions/abea95b2-ada8-47d8-821e-036738c3d614

import Mathlib
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_a4.hex_84.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamLog
import Definitions.hex_66.hex_4a.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_CrisTheta
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Theorems.hex_dc.hex_2b.Thm_Reformulated_AutPerF_BdR_mem_fil_iff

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
universe u v
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
  [IsDomain R] [ValuationRing R] [CharZero R] [IsAlgClosed (FractionRing R)]
variable {S : Type v} [CommRing S] [Fact ¬IsUnit (p : S)] [IsAdicComplete (span {(p : S)}) S]
  [IsDomain S] [ValuationRing S] [CharZero S] [IsAlgClosed (FractionRing S)]
open Reformulated.AutPerF.Bcris
theorem solution (i : ℤ) (x : Bcris p R) : x ∈ fil p R i ↔ toBdR p R x ∈ BdR.fil p R i := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold fil; try unfold toBdR; try unfold BdR.fil; first | tauto | simp_all | grind | aesop)
