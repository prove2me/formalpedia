-- Prove2me | solution 3 for GroundTheory.Automorphic.AutomorphicForm.coe_unipGL_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:54.237531+00:00
-- url     : https://prove2.me/submissions/4509807b-1e61-4fb3-97f3-5aab48019809

import Mathlib
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {n r : ℕ} {R : Type*} [CommRing R]
theorem solution (X : UPos n r → R) :
    (((unipGL X)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = unipMatrix (-X) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold unipMatrix; first | rfl | simp_all | ring | omega | grind | aesop)
