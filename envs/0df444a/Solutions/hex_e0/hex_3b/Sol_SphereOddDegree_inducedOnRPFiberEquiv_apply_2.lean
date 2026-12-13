-- Prove2me | solution 2 for SphereOddDegree.inducedOnRPFiberEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:16.332984+00:00
-- url     : https://prove2.me/submissions/0b50a39d-c3e8-4edc-9e3d-7aacfef27159

import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_d5.hex_8a.Def_NRR_OddSphereDegree_DoubleCoverClass
set_option autoImplicit true
set_option linter.style.haveILetI false
noncomputable section
open SphereOddDegree
open CategoryTheory
theorem solution (n : ℕ) (f : C(Sphere n, Sphere n)) (hf : IsOddMap f)
    {q : RP n} (e : proj n ⁻¹' {q}) :
    inducedOnRPFiberEquiv n f hf q e = inducedOnRPFiberMap n f hf e := by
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
  | (try unfold inducedOnRPFiberEquiv; try unfold inducedOnRPFiberMap; first | rfl | simp_all | ring | omega | grind | aesop)
