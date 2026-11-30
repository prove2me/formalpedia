-- Prove2me | solution 1 for GlobalTheory.T.diagonalPullbackPower_isRigidified_relAmple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:20:39.581572+00:00
-- url     : https://prove2.me/submissions/1b06acac-5640-46d2-ad35-04dff0cf1a30

import Mathlib
import Definitions.hex_ac.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalPullbackPowerIsRigidifiedRelAmple
import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
import Definitions.hex_81.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalPullbackPowerIsRigidifiedRelAmpleStatement
import Theorems.hex_4b.hex_0a.Thm_GlobalTheory_ActFin_DiagPow_diagPow_isLB_rigidified_relAmple


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A] (Q : LB (A ⊗ A).left), QHyp A Q → ∀ (d : ℕ), 0 < d → (diagPow A Q d).IsLB ∧ Out.Rigidified A (diagPow A Q d) ∧ Out.RelAmple A (diagPow A Q d) := by
  first | (exact @GlobalTheory.ActFin.DiagPow.diagPow_isLB_rigidified_relAmple) | (exact GlobalTheory.ActFin.DiagPow.diagPow_isLB_rigidified_relAmple) | (intros; apply GlobalTheory.ActFin.DiagPow.diagPow_isLB_rigidified_relAmple  <;> assumption)
end _root_.GlobalTheory.T
