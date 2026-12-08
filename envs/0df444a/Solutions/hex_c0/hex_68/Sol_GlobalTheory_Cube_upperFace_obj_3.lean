-- Prove2me | solution 3 for GlobalTheory.Cube.upperFace_obj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:00:25.339035+00:00
-- url     : https://prove2.me/submissions/911af754-72ac-48ef-9570-3996e256f268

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold upperFace; try unfold obj; try unfold A.obj; first | rfl | ring | abel | norm_num | simp_all | grind)
