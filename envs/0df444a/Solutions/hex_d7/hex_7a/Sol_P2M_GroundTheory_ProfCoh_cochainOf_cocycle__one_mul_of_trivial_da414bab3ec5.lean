-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cochainOf_cocycle__one_mul_of_trivial_da414bab3ec5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:09:09.752611+00:00
-- url     : https://prove2.me/submissions/156db4f9-a24e-4d5b-a2be-fd5b6dbb16c3

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (A : Rep.{u} k G) [IsDiscreteRep A]
    (hA : ∀ (g : G) (a : A), A.ρ g a = a) (z : cocycles A 1) (g h : G) :
    cochainOf A (cocycleι A 1 z) ![g * h] =
      cochainOf A (cocycleι A 1 z) ![g] + cochainOf A (cocycleι A 1 z) ![h] := by
  have e := congrFun (d_cocycleι z) ![g, h]
  rw [inhomogeneousCochains_d_one_apply_vec, hA, Pi.zero_apply] at e
  rw [← sub_eq_zero, ← neg_eq_zero, ← e]
  abel
end GroundTheory.ProfCoh
