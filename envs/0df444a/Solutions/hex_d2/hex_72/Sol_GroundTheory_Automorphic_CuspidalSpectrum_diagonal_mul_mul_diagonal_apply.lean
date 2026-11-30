-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.diagonal_mul_mul_diagonal_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:02:09.220383+00:00
-- url     : https://prove2.me/submissions/96cb373d-4435-4ba2-8690-b3f68b94c40e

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
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {R : Type*} [CommRing R] (e d : Fin n → R)
    (Z : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (Matrix.diagonal e * Z * Matrix.diagonal d) i j = e i * Z i j * d j := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
end GroundTheory.Automorphic.CuspidalSpectrum
