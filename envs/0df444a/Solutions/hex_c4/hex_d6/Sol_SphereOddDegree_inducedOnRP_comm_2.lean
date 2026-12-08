-- Prove2me | solution 2 for SphereOddDegree.inducedOnRP_comm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:04:09.784848+00:00
-- url     : https://prove2.me/submissions/c039c159-869b-4f24-ad5a-37b87ec3865f

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
set_option autoImplicit true
noncomputable section
open SphereOddDegree
theorem solution
  {n : ℕ}
  (f : C(Sphere n, Sphere n))
  (hf : IsOddMap f) :
  ∀ x : Sphere n,
    inducedOnRP f hf (proj n x) = proj n (f x) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Sphere; try unfold inducedOnRP; try unfold proj; first | rfl | omega | ring | norm_num | simp_all | grind)
