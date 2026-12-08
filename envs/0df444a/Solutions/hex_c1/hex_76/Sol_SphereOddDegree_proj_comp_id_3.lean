-- Prove2me | solution 3 for SphereOddDegree.proj_comp_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:17:12.255914+00:00
-- url     : https://prove2.me/submissions/c94eb87e-42e2-43f8-817f-56a62419a80e

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree
theorem solution (n : ℕ) :
    (proj n).comp (ContinuousMap.id (Sphere n)) = proj n := by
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
  | (try unfold proj; try unfold comp; try unfold ContinuousMap.id; first | rfl | simp_all | ring | omega | grind | aesop)
