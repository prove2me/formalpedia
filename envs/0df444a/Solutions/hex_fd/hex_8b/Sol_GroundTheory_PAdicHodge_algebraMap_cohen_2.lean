-- Prove2me | solution 2 for GroundTheory.PAdicHodge.algebraMap_cohen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:40:44.825618+00:00
-- url     : https://prove2.me/submissions/881211af-9277-419b-b6df-7f589be61d39

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open IsLocalRing WittVector Ideal
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
theorem solution :
    algebraMap (WittVector p (ResidueField (normInteger K))) (normInteger K) = cohenMap K p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
