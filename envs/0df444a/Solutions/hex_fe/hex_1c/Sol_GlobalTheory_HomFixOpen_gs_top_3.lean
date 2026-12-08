-- Prove2me | solution 3 for GlobalTheory.HomFixOpen.gs_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:15.9708+00:00
-- url     : https://prove2.me/submissions/868fd58f-7281-4d6a-a93f-ed02cf1ff264

import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_37.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGeneratingCombinationMatrixLocus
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
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixOpen
variable {A₀ X T : Scheme.{0}} {N : LB A₀} {mA mB : ℕ}
theorem solution {Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (z : X) (c : Γ(Z, ⊤)) :
    gs f z ⊤ (g.appTop.hom c) = gs (f ≫ g) z ⊤ c := by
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
  | (try unfold g.appTop.hom; first | rfl | simp_all | ring | omega | grind | aesop)
