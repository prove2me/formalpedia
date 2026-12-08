-- Prove2me | solution 3 for GroundTheory.Automorphic.Spherical.permCoord_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:37:46.951188+00:00
-- url     : https://prove2.me/submissions/03d046bd-0410-4589-806e-3b7dbb225a70

import Mathlib
import Definitions.hex_a2.hex_c8.Def_GroundTheory_AutomorphicForms_SphericalLaurent
import Definitions.hex_a4.hex_4e.Def_GroundTheory_AutomorphicForms_SatakeSymmetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open AddMonoidAlgebra MvPolynomial
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
theorem solution (σ : Equiv.Perm (Fin n)) (l : Fin n → ℤ) : permCoord σ l = l ∘ σ.symm := by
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
  | (try unfold permCoord; try unfold symm; first | rfl | simp_all | ring | omega | grind | aesop)
