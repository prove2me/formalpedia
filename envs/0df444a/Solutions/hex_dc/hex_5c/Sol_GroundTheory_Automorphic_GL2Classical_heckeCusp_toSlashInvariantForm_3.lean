-- Prove2me | solution 3 for GroundTheory.Automorphic.GL2Classical.heckeCusp_toSlashInvariantForm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:05:30.268482+00:00
-- url     : https://prove2.me/submissions/dc28a255-560e-4f56-8e84-c58f77c8573f

import Mathlib
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
import Definitions.hex_71.hex_3f.Def_GroundTheory_AutomorphicForms_GL2Classical_Automorphic
import Definitions.hex_1b.hex_8d.Def_GroundTheory_AutomorphicForms_HeckeAlgebraLevel
import Definitions.hex_41.hex_a4.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped Pointwise MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {k : ℤ}
variable (N : ℕ) [NeZero N] (p : ℕ) [NeZero p]
variable [Fact p.Prime]
open scoped Manifold
variable (k)
variable {k}
theorem solution (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    (heckeCusp N p k f).toSlashInvariantForm = heckeSlash N p k f.toSlashInvariantForm := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold toSlashInvariantForm; try unfold f.toSlashInvariantForm; first | rfl | omega | ring | norm_num | simp_all | grind)
