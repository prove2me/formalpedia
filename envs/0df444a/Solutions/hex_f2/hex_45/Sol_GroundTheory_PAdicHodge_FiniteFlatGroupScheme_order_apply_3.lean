-- Prove2me | solution 3 for GroundTheory.PAdicHodge.FiniteFlatGroupScheme.order_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:48.230762+00:00
-- url     : https://prove2.me/submissions/c81fa8a0-0f73-419b-9762-e11ce24f7518

import Mathlib
import Definitions.hex_ba.hex_7b.Def_GroundTheory_PAdicHodge_FiniteFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
noncomputable section
open Coalgebra Bialgebra HopfAlgebra WithConv CategoryTheory Algebra.TensorProduct
universe u v w w'
open GroundTheory.PAdicHodge.FiniteFlatGroupScheme
attribute [instance] commRing hopfAlgebra isCocomm finite projective
variable {R : Type u} [CommRing R]
theorem solution (G : FiniteFlatGroupScheme.{u, v} R) (p : PrimeSpectrum R) :
    G.order p = Module.rankAtStalk G.H p := by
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
  | (try unfold G.order; try unfold Module.rankAtStalk; try unfold G.H; first | rfl | simp_all | ring | omega | grind | aesop)
