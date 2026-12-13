-- Prove2me | solution 2 for SphereOddDegree.projMonodromyHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:02:52.6382+00:00
-- url     : https://prove2.me/submissions/2488bd7c-47df-4b9c-8eb2-01010b9aa66d

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval
theorem solution (n : ℕ) (x : RP n)
    (a : FundamentalGroup (RP n) x) :
    projMonodromyHom n x a = projMonodromyPerm n (FundamentalGroup.toPath a) := by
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
  | (try unfold projMonodromyHom; try unfold projMonodromyPerm; try unfold FundamentalGroup.toPath; first | rfl | simp_all | ring | omega | grind | aesop)
