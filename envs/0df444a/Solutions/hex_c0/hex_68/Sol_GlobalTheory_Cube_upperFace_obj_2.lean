-- Prove2me | solution 2 for GlobalTheory.Cube.upperFace_obj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:01:15.340259+00:00
-- url     : https://prove2.me/submissions/99cc51fb-2c6f-4300-830a-425c7884ec84

import Mathlib
import Definitions.hex_59.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsIsoTermComparisonRestrictScalars
import Definitions.hex_da.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexAcyclicIffQuasiIsoCechAug
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits HomologicalComplex
universe v u
open GlobalTheory
open GlobalTheory.Cube
variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ] {R : Type u} [Ring R]
variable (e : κ ↪o ι) (i : ι)
theorem solution (A : Cube.{v} ι R) (s : Finset κ) :
    (upperFace e i A).obj s = A.obj (insert i (s.map e.toEmbedding)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
