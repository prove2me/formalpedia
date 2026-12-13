-- Prove2me | solution 2 for GlobalTheory.Poinc.Eq8.DiagMat.act_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:47.543098+00:00
-- url     : https://prove2.me/submissions/e470ac4b-f3d1-402f-9ac6-d6de9d367699

import Mathlib
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_3f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOfMatRel
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_5f.hex_18.Thm_GlobalTheory_ToSplit_act_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 GlobalTheory.Poinc.Eq8.DiagMat
theorem solution (M : Matrix (Fin 8) (Fin 8) ℤ) {X : Type} [AddCommGroup X] (c : Fin 8 → X) (v : Fin 8) :
    act M X c v = ∑ u, M v u • c u := by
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
  | (try unfold act; first | rfl | simp_all | ring | omega | grind | aesop)
