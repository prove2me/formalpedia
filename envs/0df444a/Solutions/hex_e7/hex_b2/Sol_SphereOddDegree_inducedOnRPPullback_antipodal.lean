-- Prove2me | solution 1 for SphereOddDegree.inducedOnRPPullback_antipodal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:55:13.272288+00:00
-- url     : https://prove2.me/submissions/d0053609-b3f4-49bc-9f01-9e5f3c2368d0

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Definitions.hex_90.hex_aa.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomologyHomotopyInvariance
import Definitions.hex_28.hex_81.Def_NRR_OddSphereDegree_RealProjectiveSpace
import Definitions.hex_14.hex_86.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductPowers
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
import Definitions.hex_49.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_InducedOnRPCohomology
import Theorems.hex_df.hex_5a.Thm_SphereOddDegree_inducedOnRP_antipodal
import Theorems.hex_55.hex_81.Thm_SphereOddDegree_isOddMap_antipodal


set_option autoImplicit true
noncomputable section
open CategoryTheory AlgebraicTopology
open SphereOddDegree
namespace SphereOddDegree
theorem _root_.solution (n k : ℕ) :
    inducedOnRPPullback (antipodal n) (isOddMap_antipodal n) k = 𝟙 (rpCohomology n k) := by
  rw [inducedOnRPPullback, inducedOnRP_antipodal,
    show (TopCat.ofHom (ContinuousMap.id (RP n))) = 𝟙 (TopCat.of (RP n)) from rfl, op_id]
  exact (singularCohomologyZMod2 k).map_id _
end SphereOddDegree
