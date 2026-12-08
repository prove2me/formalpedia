-- Prove2me | solution 3 for GroundTheory.Global.mem_homConstSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:16:26.063747+00:00
-- url     : https://prove2.me/submissions/7d7e0fff-fef5-49fe-9fd5-d5db6c96a0a4

import Mathlib
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
import Definitions.hex_9c.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Endomorphisms
import Definitions.hex_38.hex_91.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open WeierstrassCurve GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point)
noncomputable section
open GroundTheory GroundTheory.Global
universe u
open Elliptic
variable {F F' : Type u} [Field F] [Field F'] [IsAlgClosed F] [IsAlgClosed F'] [DecidableEq F]
  [DecidableEq F']
variable {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
theorem solution {c : F} :
    c ∈ homConstSet E E' ↔ ∃ Q : isogHom E E', homConst E E' Q = c := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold isogHom; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
