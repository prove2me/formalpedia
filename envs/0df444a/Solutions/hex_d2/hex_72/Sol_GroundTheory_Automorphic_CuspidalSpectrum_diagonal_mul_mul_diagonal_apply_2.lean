-- Prove2me | solution 2 for GroundTheory.Automorphic.CuspidalSpectrum.diagonal_mul_mul_diagonal_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:45:20.708045+00:00
-- url     : https://prove2.me/submissions/53d970b6-4304-4bb7-95cd-d9dc292ef5dc

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Filter Topology Matrix
open scoped NumberField.AdeleRing Classical
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution {R : Type*} [CommRing R] (e d : Fin n → R)
    (Z : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (Matrix.diagonal e * Z * Matrix.diagonal d) i j = e i * Z i j * d j := by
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
  | (try unfold Matrix.diagonal; first | rfl | simp_all | ring | omega | grind | aesop)
