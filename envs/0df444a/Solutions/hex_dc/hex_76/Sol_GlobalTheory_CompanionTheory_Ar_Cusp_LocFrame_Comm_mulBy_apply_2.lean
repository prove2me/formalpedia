-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.Comm.mulBy_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:30:17.249612+00:00
-- url     : https://prove2.me/submissions/08442c52-1cd0-48f6-a987-cda1292b872d

import Mathlib
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Definitions.hex_10.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GluedLatticeFiniteIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.Comm
variable {L : Type} [Field L] [NumberField L] {n : ℕ}
theorem solution (b : 𝓞 L) (x : Fin n → L) (i : Fin n) : mulBy b x i = (b : L) * x i := by 
  rfl
