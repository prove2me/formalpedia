-- Prove2me | solution 1 for SphereOddDegree.proj_comp_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:05.732943+00:00
-- url     : https://prove2.me/submissions/397238a1-5d87-4504-b639-b3d92610b05f

import Definitions.hex_e1.hex_4e.Def_NRR_OddSphereDegree_Antipodal
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace

set_option autoImplicit true
noncomputable section
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n : ℕ) :
    (proj n).comp (ContinuousMap.id (Sphere n)) = proj n :=
  rfl
end SphereOddDegree
