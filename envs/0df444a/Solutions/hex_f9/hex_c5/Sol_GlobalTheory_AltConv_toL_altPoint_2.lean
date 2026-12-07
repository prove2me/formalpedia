-- Prove2me | solution 2 for GlobalTheory.AltConv.toL_altPoint
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:30:28.398009+00:00
-- url     : https://prove2.me/submissions/205bc6e5-c2b3-4c6a-91d5-86ab59500049

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_e5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOneAddOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.AltConv
open GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
theorem solution {m : ℕ} (Y : Fin m → Mat E a) (ε : Fin m → Bool) :
    toL (altPoint Y ε) = altPoint (fun i => toL (Y i)) ε := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
