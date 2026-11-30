-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.sum_zmod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:01:48.266302+00:00
-- url     : https://prove2.me/submissions/59ce46a2-78b6-4604-abf9-beb5dbec094d

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution (n : ℕ) [NeZero n] (g : ℕ → ℝ) : ∑ s : ZMod n, g s.val = ∑ a ∈ Finset.range n, g a := by
  refine Finset.sum_bij (fun s _ => s.val) (fun s _ => Finset.mem_range.2 (ZMod.val_lt s))
    (fun a _ b _ h => ZMod.val_injective n h) ?_ (fun _ _ => rfl)
  intro a ha
  exact ⟨(a : ZMod n), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.1 ha)⟩
end Formalism.MainNotions.OrbitPlaces
