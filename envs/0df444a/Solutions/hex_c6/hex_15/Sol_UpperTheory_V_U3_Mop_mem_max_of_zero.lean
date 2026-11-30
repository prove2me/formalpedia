-- Prove2me | solution 1 for UpperTheory.V.U3.Mop.mem_max_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:40:54.308405+00:00
-- url     : https://prove2.me/submissions/15982729-8405-4f18-8eb8-40a9c698e45d

import Definitions.hex_af.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_IsLocPres
import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_c2.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueFixedPointOfAdicContraction
import Definitions.hex_74.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_MopBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.U3 UpperTheory.V.U3.Mop
namespace UpperTheory.V.U3.Mop
theorem _root_.solution {O R : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [CommRing R] [Algebra O R] [IsCO O R] (x : R →ₐ[O] O) {z : R} (hz : x z = 0) :
    z ∈ maximalIdeal R := by
  rw [← res_eq_zero_iff O, ← res_map x, hz, map_zero]
end UpperTheory.V.U3.Mop
