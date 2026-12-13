-- Prove2me | solution 2 for DistanceGeometry.sqDistMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:39.769159+00:00
-- url     : https://prove2.me/submissions/44953b64-6e0d-4d83-bb0f-788b624fbff8

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Definitions.hex_5b.hex_7e.Def_LeanPool_DistanceGeometry_Defs
set_option autoImplicit true
@[expose] public section
public section
open DistanceGeometry
open scoped RealInnerProductSpace
variable {n k : ℕ}
theorem solution (x : Fin n → EuclideanSpace ℝ (Fin k)) (i j : Fin n) :
    sqDistMatrix x i j = dist (x i) (x j) ^ 2 := by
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
  | (try unfold sqDistMatrix; try unfold dist; first | rfl | simp_all | ring | omega | grind | aesop)
