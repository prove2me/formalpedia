-- Prove2me | solution 2 for DistanceGeometry.cayleyMenger_succ_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:56.515482+00:00
-- url     : https://prove2.me/submissions/b24b5394-ced4-4324-9887-44603f744a88

module
public import Definitions.hex_5b.hex_7e.Def_LeanPool_DistanceGeometry_Defs
public import Definitions.hex_d7.hex_4b.Def_LeanPool_DistanceGeometry_Schoenberg
public import Definitions.hex_3d.hex_a1.Def_LeanPool_DistanceGeometry_CayleyMengerVolume
set_option autoImplicit true
@[expose] public section
public section
open DistanceGeometry
open Matrix
open scoped RealInnerProductSpace
variable {n : ℕ}
theorem solution (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) : cayleyMenger D i.succ 0 = 1 := by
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
  | (try unfold cayleyMenger; try unfold i.succ; first | rfl | simp_all | ring | omega | grind | aesop)
