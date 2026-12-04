-- Prove2me | solution 1 for GroundTheory.Global.cosetAverage_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:47:29.236897+00:00
-- url     : https://prove2.me/submissions/28e36119-83b9-4b5a-935b-0ff3f52808a0

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField Filter Topology ComplexConjugate
open GroundTheory GroundTheory.Global
variable {G : Type*} [Group G]
namespace GroundTheory.Global
theorem _root_.solution (I : Subgroup G) [Fintype I] (f : G → ℂ) (g : G) :
    cosetAverage I f g = (Nat.card I : ℂ)⁻¹ * ∑ i : I, f (g * i) := by
  rw [cosetAverage, finsum_eq_sum_of_fintype]
end GroundTheory.Global
