-- Prove2me | solution 1 for SphereOddDegree.antipodal_ne_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:53:53.222055+00:00
-- url     : https://prove2.me/submissions/57638c53-e9a2-417a-b194-2fb9cdd9f9d1

import Definitions.hex_4f.hex_21.Def_NRR_OddSphereDegree_Basic
import Mathlib.Analysis.Normed.Module.Ball.Action
import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution {n : ℕ} (x : Sphere n) : -x ≠ x :=
  (ne_neg_of_mem_unit_sphere ℝ x).symm
end SphereOddDegree
